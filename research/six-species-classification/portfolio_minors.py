"""Exact principal minors of a nonnegative mixture of face growth matrices."""
import argparse
import csv
import gzip
from functools import lru_cache
from graphlib import TopologicalSorter
from itertools import combinations
import json
from pathlib import Path

from invasion_query import polynomials, setup
from anchored_graph import canonical_masks


DIRECTORY = Path(__file__).resolve().parent


def mixed_minors(pattern, supports, *, subpatterns=False):
    """Build the signed minor oracle for the mixture of these supports.

    Each variable gets a binary field large enough for exponent n. Therefore
    adding packed exponents multiplies monomials without carry or aliasing.
    All coefficients are arbitrary-precision integers.
    """
    entries, gains = setup(pattern, include_subpatterns=subpatterns)
    n = len(entries)
    supports = sorted(set(supports))
    if not supports or any(not 0 <= s < (1 << n)-1 for s in supports):
        raise ValueError("Expected a nonempty list of proper support masks")
    # At gain zero the surviving off-diagonal interactions form a directed
    # acyclic graph. All its bordered Schur matrices are triangular in one
    # order, with unit diagonal at the missing species.
    TopologicalSorter({i: {j for j, (c, m) in enumerate(row) if i != j and c and not m}
                       for i, row in enumerate(entries)}).prepare()
    bits = n.bit_length()
    growth = polynomials(entries)

    @lru_cache(None)
    def pack(mask):
        return sum(1 << (bits*k) for k in range(gains) if mask >> k & 1)

    mixed = [[{} for _ in range(n)] for _ in range(n)]
    for number, support in enumerate(supports):
        weight = 1 << (bits*(gains+number))
        for i in range(n):
            if support >> i & 1:
                continue
            for (mask, j), coefficient in growth[support, i].items():
                mixed[i][j][weight + pack(mask)] = coefficient

    @lru_cache(None)
    def determinant(rows, columns):
        if len(rows) == 1:
            return mixed[rows[0]][columns[0]]
        result = {}
        for position, j in enumerate(columns):
            entry = mixed[rows[0]][j]
            if entry:
                rest = determinant(rows[1:], columns[:position] + columns[position+1:])
                sign = (-1)**position
                for m, a in entry.items():
                    for k, b in rest.items():
                        result[m+k] = result.get(m+k, 0) + sign*a*b
        return {k:c for k,c in result.items() if c}

    return determinant, bits, gains


def portfolio_minors(pattern, supports, *, subpatterns=False):
    """Return True only on completing all nonnegative-coefficient tests."""
    determinant, _, _ = mixed_minors(pattern, supports, subpatterns=subpatterns)
    n = len(pattern.split("/"))
    for size in range(1, n+1):
        for subset in combinations(range(n), size):
            if any(c < 0 for c in determinant(subset, subset).values()):
                return False
    return True


def check_ten():
    records = json.loads((DIRECTORY / "portfolio-ten.json").read_text())
    sizes = []
    for record in records:
        supports = {s for path in record["paths"] for s in path}
        if not portfolio_minors(record["pattern"], supports):
            raise ValueError(f"Portfolio certificate failed for {record['id']}")
        sizes.append(len(supports))
    if sorted(sizes) != [6,8,8,8]:
        raise ValueError("Unexpected ten-interaction support families")
    expected = sorted(canonical_masks(r["pattern"].split("/")) for r in records)
    with gzip.open(DIRECTORY / "portfolio-ten.tsv.gz", "rt", encoding="ascii") as stream:
        rows = csv.DictReader(stream, delimiter="\t")
        masks = [(int(r["support_hex"],16), int(r["negative_hex"],16)) for r in rows]
    if masks != expected:
        raise ValueError("The canonical classification table differs from the four verified patterns")
    with (DIRECTORY / "new-obstructions-fast.tsv").open() as stream:
        seeds = {r["name"]: r["pattern"] for r in csv.DictReader(stream, delimiter="\t")}
    for name in ("T1","T2","F1","F2"):
        supports = [57,58,60] if name.startswith("T") else [51,57,60,54]
        if portfolio_minors(seeds[name], supports):
            raise ValueError(f"An attracting cycle incorrectly passed: {name}")
    print("Verified all principal-minor coefficients for four complete ten-interaction "
          "support families and rejected four attracting-cycle controls.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pattern", help="test an individual signed matrix")
    parser.add_argument("--supports", nargs="+", type=int, help="decimal support masks")
    parser.add_argument("--subpatterns", action="store_true", help="allow gains to vanish")
    args = parser.parse_args()
    if args.pattern is None and args.supports is None:
        check_ten()
    elif args.pattern and args.supports:
        print(portfolio_minors(args.pattern, args.supports, subpatterns=args.subpatterns))
    else:
        parser.error("--pattern and --supports are required together")
