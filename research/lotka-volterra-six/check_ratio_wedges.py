"""Audit the all-exponent blocker test and its determinant expansion."""
from fractions import Fraction
from itertools import combinations, product
from math import prod
from random import Random

from classify import MOTIFS, SIX
from invasion_query import polynomials, setup
from invasion_ratio_wedges import determinant


def check_intervals():
    values = list(product(range(-2, 3), repeat=2))
    for rows in combinations(values, 3):
        critical = {Fraction(x, y) for x, y in rows if y and x*y > 0}
        points = sorted({Fraction(0), *critical})
        samples = [(a+b)/2 for a, b in zip(points, points[1:])] + [points[-1]+1]
        exists = any(all(x > p*y for x, y in rows) for p in samples)
        blocked = (any(x <= 0 <= y for x, y in rows)
                   or any(x*y2-x2*y <= 0 for x, y in rows for x2, y2 in rows
                          if x < 0 and y < 0 and x2 > 0 and y2 > 0))
        if exists == blocked:
            raise ValueError(("strict interval", rows))


def check_determinants():
    rng = Random(91)
    count = 0
    for pattern, optional in product((MOTIFS[0], SIX), (False, True)):
        entries, ng = setup(pattern, optional)
        n = len(entries)
        positive = [rng.randrange(1, 5) for _ in range(n)]
        gains = [rng.randrange(0 if optional else 1, 5) for _ in range(ng)]
        polys = polynomials(entries)
        masks = {m for p in polys.values() for m, _ in p}
        def monomial(mask):
            return prod(g for k, g in enumerate(gains) if mask >> k & 1)
        factors = {m: monomial(m) for m in masks}
        a = {key: sum(c*factors[m]*positive[i] for (m, i), c in p.items())
             for key, p in polys.items()}
        for i, j in combinations(range(n), 2):
            supports = [s for s in range(1 << n) if not s & ((1 << i) | (1 << j))]
            for s, t in combinations(supports, 2):
                expected = a[s,i]*a[t,j] - a[t,i]*a[s,j]
                coeffs = determinant(polys[s,i], polys[t,j], polys[t,i], polys[s,j])
                value = sum(c*monomial(union)*monomial(intersection)*positive[k]*positive[l]
                            for (union, intersection, k, l), c in coeffs.items())
                if value != expected:
                    raise ValueError((pattern, s, t, i, j))
                count += 1
    return count


if __name__ == "__main__":
    check_intervals()
    print(f"All strict interval comparisons and {check_determinants()} determinant evaluations agree.")
