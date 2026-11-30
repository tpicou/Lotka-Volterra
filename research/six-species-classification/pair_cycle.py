"""Check exact boundary-repulsion certificates for rings of two-missing-species supports."""
import argparse
import csv
from collections import Counter, defaultdict
from functools import lru_cache, reduce
from itertools import permutations
from pathlib import Path

from invasion_query import setup
from row_dual import minor_expansion, parse_scope_field


def multiply(left, right):
    result = defaultdict(int)
    for m, a in left.items():
        for n, b in right.items():
            result[m+n] += a*b
    return {m: a for m, a in result.items() if a}


def polynomial_product(factors):
    return reduce(multiply, factors, {0: 1})


class PairCycle:
    def __init__(self, pattern):
        entries, gains = setup(pattern)
        self.size = len(entries)
        # Each determinant is multilinear. None of the products below uses
        # more than 2n determinants. Addition of exponents cannot carry.
        width = (2*self.size).bit_length()
        raw = minor_expansion(entries)

        @lru_cache(None)
        def pack(mask):
            return sum(1 << (width*j) for j in range(gains) if mask >> j & 1)

        @lru_cache(None)
        def det(rows, columns):
            return {pack(mask): coeff for mask, coeff in raw(rows, columns).items()}

        self.det = det
        self.indices = tuple(range(self.size))
        self.principal = lru_cache(None)(self.principal)
        self.adjugate = lru_cache(None)(self.adjugate)
        self.edge_minors = lru_cache(None)(self.edge_minors)
        self.repels = lru_cache(None)(self.repels)

    def without(self, *indices):
        return tuple(i for i in self.indices if i not in indices)

    def principal(self, indices):
        poly = self.det(indices, indices)
        if poly.get(0, 0) <= 0 or any(c < 0 for c in poly.values()):
            raise ValueError("A positive-principal-minor certificate is required")
        return poly

    def adjugate(self, i, j):
        sign = (-1)**(i+j)
        return {m: sign*c for m, c in self.det(self.without(j), self.without(i)).items()}

    def edge_minors(self, i, j):
        """Recheck Jacobi's complementary-minor identity with integer coefficients."""
        u2 = multiply(self.principal(self.without(i)), self.principal(self.without(j)))
        v2 = multiply(self.principal(self.indices), self.principal(self.without(i, j)))
        cross = multiply(self.adjugate(i, j), self.adjugate(j, i))
        if any(u2.get(m, 0)-cross.get(m, 0) != v2.get(m, 0)
               for m in u2.keys() | v2.keys() | cross.keys()):
            raise ValueError("Complementary-minor identity failed")
        return u2, v2

    def repels(self, ring):
        """Check the adjugate-product upper bound on the simple directed species ring."""
        if len(set(ring)) != len(ring) or len(ring) < 2 or not set(ring) <= set(self.indices):
            raise ValueError("A simple directed ring of at least two species is required")
        edges = tuple(zip(ring, ring[1:]+ring[:1]))
        edge_terms = [self.edge_minors(i, j) for i, j in edges]
        principal = polynomial_product(self.principal(self.without(i)) for i in ring)
        entries = [self.adjugate(i, j) for i, j in edges]
        # In a loss-to-gain circuit, every crossing cofactor is positive.
        # Upper-bound each individually before multiplication if this suffices.
        majorant = polynomial_product({m: c for m, c in entry.items() if c > 0} for entry in entries)
        if all(c <= principal.get(m, 0) for m, c in majorant.items()):
            return True
        crossing = polynomial_product(entries)
        excess = {m: c-principal.get(m, 0) for m, c in crossing.items() if c > principal.get(m, 0)}
        below = polynomial_product(v2 for _, v2 in edge_terms)
        squared = multiply(excess, excess)
        if all(below.get(m, 0) >= c for m, c in squared.items()):
            return True
        # Squaring each positive local denominator gives a strict lower bound
        # by dropping the cross term 2 sqrt(G_ii G_jj D D_S) on every edge.
        factors = []
        for u2, v2 in edge_terms:
            factors.append({m: u2.get(m, 0)+v2.get(m, 0) for m in u2.keys() | v2.keys()})
        bound = polynomial_product(factors)
        return all(bound.get(m, 0) >= c for m, c in multiply(crossing, crossing).items())

    def mixture_repels(self, supports, high, low):
        """Rule out a nonpositive mixture of any of the given supports.

        This checks all sign-compatible simple cycles of the possible loss-to-gain
        graph. A ring certificate includes the case of zero loss. An unicyclic
        path through the same undirected edge in both directions cannot occur at
        a single support with two fixed invasion rates.
        """
        full = (1 << self.size)-1
        edges = [[] for _ in self.indices]
        for support in supports:
            missing = [i for i in self.indices if (full ^ support) >> i & 1]
            if len(missing) == 1:
                continue
            if len(missing) != 2:
                return False
            for loss, gain in permutations(missing):
                if not high[loss] >> support & 1 and not low[gain] >> support & 1:
                    edges[loss].append(gain)

        def visit(path):
            for j in edges[path[-1]]:
                if j == path[0]:
                    if len(path) >= 3 and not self.repels(path):
                        return False
                elif j > path[0] and j not in path and not visit(path+(j,)):
                    return False
            return True

        return all(visit((i,)) for i in self.indices)


def itinerary_rings(field):
    """Extract simple one-gain itineraries covering an entire closure record,
    where all supports miss two species and the loss-to-gain edges form a ring."""
    result = set()
    for mask, high, low in parse_scope_field(field):
        supports = tuple(s for s in range(1, 63) if mask >> s & 1)
        if not supports or any(s.bit_count() != 4 for s in supports):
            continue
        for tail in permutations(supports[1:]):
            path = (supports[0],)+tail
            edges = {}
            for x, y in zip(path, path[1:]+path[:1]):
                gain = y & ~x
                if gain.bit_count() != 1 or (63 ^ x ^ gain).bit_count() != 1:
                    break
                j = gain.bit_length()-1
                i = (63 ^ x ^ gain).bit_length()-1
                exit_loss = x & ~y
                if (low[j] >> x & 1 or high[i] >> x & 1 or i in edges
                        or any(high[t] >> y & 1 for t in range(6) if exit_loss >> t & 1)):
                    break
                edges[i] = j
            else:
                ring = [min(edges)]
                for _ in range(len(edges)-1):
                    j = edges.get(ring[-1])
                    if j is None or j in ring:
                        break
                    ring.append(j)
                else:
                    if edges.get(ring[-1]) == ring[0]:
                        result.add((path, tuple(ring)))
    return sorted(result)


def scan(frontier_file, scopes_file):
    with Path(frontier_file).open() as stream:
        patterns = {(r["support_hex"], r["negative_hex"]): r["pattern"]
                    for r in csv.DictReader(stream, delimiter="\t")}
    found, summary = set(), Counter()
    with Path(scopes_file).open() as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            key = row["support_hex"], row["negative_hex"]
            if key not in patterns:
                continue
            if key in found or not row["cycle_support_masks"] or row["cycle_support_masks"] == "LIMIT":
                raise ValueError(f"Missing or duplicate closure enumeration for {key}")
            found.add(key)
            solver = PairCycle(patterns[key])
            for path, ring in itinerary_rings(row["cycle_support_masks"]):
                result = solver.repels(ring)
                summary[len(ring), result] += 1
                print(*key, ",".join(map(str, path)), ",".join(map(str, ring)), int(result), sep="\t")
    if found != set(patterns):
        raise ValueError("The scope file does not cover the supplied frontier")
    return summary


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("frontier", help="TSV with support_hex, negative_hex and pattern")
    parser.add_argument("scopes", help="Output from AnchorScopes portfolio-closure on the frontier")
    args = parser.parse_args()
    print("support_hex\tnegative_hex\tsupport_itinerary\tspecies_ring\trepels")
    scan(args.frontier, args.scopes)
