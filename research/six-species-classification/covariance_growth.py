"""Exclude nonpositive mixtures using covariances of equilibrium abundances."""
from functools import lru_cache
from itertools import combinations, product

NEG, ZERO, POS = -1, 0, 1
SIGNS = frozenset((NEG, ZERO, POS))


def difference_signs(a, b):
    """Possible signs of a minus b from separate signs of the two arguments."""
    out = set()
    for x, y in product(a, b):
        if x == y and x:
            return SIGNS
        out.add((x > y) - (x < y))
    return out


def possible_sum(signs):
    signs = set(signs) - {ZERO}
    if len(signs) == 2:
        return SIGNS
    return signs or {ZERO}


class CovarianceGrowth:
    def __init__(self, pattern):
        self.a = tuple(tuple({"-": NEG, "+": POS, "0": ZERO}[x] for x in row)
                       for row in pattern.split("/"))
        if len(self.a) != 6 or any(len(row) != 6 or row[i] != NEG for i, row in enumerate(self.a)):
            raise ValueError("Expected six rows and a strictly negative diagonal")
        self.directions = lru_cache(6000)(self.directions)

    def directions(self, s, t, high, low):
        """Overapproximate joint signs of abundance differences between two equilibria."""
        def growth(i, u):
            if u >> i & 1:
                return (ZERO,)
            if high[i] >> u & 1:
                return (POS,)
            if low[i] >> u & 1:
                return (NEG, ZERO)
            return SIGNS

        rhs = [difference_signs(growth(i, s), growth(i, t)) for i in range(6)]
        masks = []
        for i in range(6):
            b, c = (s >> i) & 1, (t >> i) & 1
            masks.append(SIGNS if b and c else (b-c,))
        candidates = []
        for d in product(*masks):
            # Growth differences cancel the intrinsic rate term in each row.
            if all(possible_sum(a*v for a, v in zip(row, d)) & rhs[i]
                   for i, row in enumerate(self.a)):
                candidates.append(d)
        return candidates

    def excludes(self, vertices, high=None, low=None):
        """Return True only if all strictly positive weights on these nodes are excluded."""
        high = tuple(high or [0]*6)
        low = tuple(low or [0]*6)
        varying = {i for i in range(6) if any(s >> i & 1 for s in vertices)
                   and any(not s >> i & 1 for s in vertices)}
        if not varying:
            return False
        possible = {i for i in range(6) if any(s >> i & 1 for s in vertices)}
        edges = set()
        for s, t in combinations(vertices, 2):
            directions = self.directions(s, t, high, low)
            if not directions:
                return True
            for d in directions:
                for i, row in enumerate(self.a):
                    for j, a in enumerate(row):
                        if i != j and a*d[i]*d[j] > 0:
                            edges.add((j, i))
        # Covariance is symmetric, so opposite-signed reciprocal entries cannot
        # both contribute strictly positively. Assign either orientation to a zero.
        opposite = [(i,j) for i,j in edges if i < j and (j,i) in edges
                    and self.a[i][j] * self.a[j][i] < 0]
        for orientation in product((0, 1), repeat=len(opposite)):
            excluded = {(j,i) if k else (i,j) for (i,j),k in zip(opposite,orientation)}
            remaining = edges-excluded
            active = possible.copy()
            while True:
                reached = {i for j,i in remaining if j in active}
                if not varying <= reached:
                    break
                if reached == active:
                    return False
                active = reached
        return True
