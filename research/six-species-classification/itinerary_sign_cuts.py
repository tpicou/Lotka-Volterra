"""Necessary sign conditions obtained by expanding rates at a visited support."""
from functools import lru_cache

from invasion_query import polynomials, setup


class AnchorCuts:
    def __init__(self, pattern, subpatterns=False):
        matrix, _ = setup(pattern, subpatterns)
        self.n = len(matrix)
        self.forced = lru_cache(None)(self.forced)
        self.residents = lru_cache(None)(self.residents)
        self.edge = lru_cache(None)(self.edge)
        self.full = (1 << self.n) - 1
        interior = polynomials(matrix)
        intrinsic = polynomials(matrix, True)
        self.signs = {}
        for anchor in range(1, self.full + 1):
            entries = []
            for (s, i), polynomial in interior.items():
                positive = negative = strict_source = 0
                terms = [(m,k,c) for (m,k),c in polynomial.items() if anchor >> k & 1]
                terms += [(m,k,c) for (m,k),c in intrinsic[s,i].items() if not anchor >> k & 1]
                for mask, k, c in terms:
                    if c > 0:
                        positive |= 1 << k
                        if not subpatterns or not mask:
                            strict_source |= 1 << k
                    else:
                        negative |= 1 << k
                entries.append((1 << (self.n*s+i), positive, negative, strict_source))
            self.signs[anchor] = entries

    def forced(self, anchor, positive, nonpositive):
        """Return masks of growth numerators whose positivity is decided."""
        plus = minus = 0
        for bit, p, m, strict in self.signs[anchor]:
            if not ((p & ~positive) | (m & ~nonpositive)) and strict & positive:
                plus |= bit
            if not ((p & ~nonpositive) | (m & ~positive)):
                minus |= bit
        return plus, minus

    def residents(self, s):
        return sum(1 << (self.n * (s ^ (1 << i)) + i) for i in range(self.n) if s >> i & 1)

    def edge(self, s, t):
        pos = self.residents(s) | self.residents(t)
        nonpos = 0
        for i in range(self.n):
            bit = 1 << i
            if t & ~s & bit:
                pos |= 1 << (self.n * s + i)
            if s & ~t & bit:
                nonpos |= 1 << (self.n * t + i)
        return pos, nonpos
