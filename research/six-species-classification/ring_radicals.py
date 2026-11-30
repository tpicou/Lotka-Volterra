"""Exact lower bounds for the sharp two-outsider cyclic growth denominator."""
from collections import defaultdict
from itertools import combinations
from math import isqrt

from invasion_query import setup
from pair_cycle import PairCycle, multiply, polynomial_product


def add(left, right):
    result = dict(left)
    for key, value in right.items():
        result[key] = result.get(key, 0) + value
    return {key: value for key, value in result.items() if value}


def remove_positive_factors(poly, gains):
    # Divide only by positive monomials and by factors proportional to 1+c*x, c>0.
    for i in range(gains):
        shift = 8*i
        smallest = min((m >> shift) & 255 for m in poly)
        poly = {m-(smallest << shift): c for m,c in poly.items()}
    for i in range(gains):
        shift, unit = 8*i, 1 << (8*i)
        constant = {m:c for m,c in poly.items() if not (m >> shift) & 255}
        linear = {m-unit:c for m,c in poly.items() if (m >> shift) & 255}
        if constant and set(constant) == set(linear):
            m = next(iter(constant))
            if constant[m]*linear[m] > 0 and all(constant[k]*linear[m] == constant[m]*linear[k]
                                                 for k in constant):
                poly = constant
    return poly


def substitute_crossing(forms, edge, gain, n, gains):
    """H>0 gives x=(B+v)/A or x=A/(B+v), with v>0 and A,B positive."""
    crossing = forms[2*n+1+edge]
    if not crossing:
        raise ValueError("The selected crossing is identically zero")
    h = remove_positive_factors(crossing, gains)
    shift, unit = 8*gain, 1 << (8*gain)
    constant = {m:c for m,c in h.items() if not (m >> shift) & 255}
    linear = {m-unit:c for m,c in h.items() if ((m >> shift) & 255) == 1}
    if not constant or not linear or len(constant)+len(linear) != len(h):
        raise ValueError("Selected crossing is not affine in this gain")
    polarity = 1 if min(linear.values()) > 0 else -1
    a = {m:polarity*c for m,c in linear.items()}
    b = {m:-polarity*c for m,c in constant.items()}
    if min(a.values()) <= 0 or min(b.values()) <= 0:
        raise ValueError("Signed crossing pivot has an indefinite factor")
    numerator, denominator = add(b,{unit:1}), a
    if polarity < 0:
        numerator, denominator = denominator, numerator
    # All original determinant forms are multilinear, so substituting x and
    # multiplying every form by the same positive denominator preserves the criterion.
    transformed = []
    for original in forms:
        zero = {m:c for m,c in original.items() if not (m >> shift) & 255}
        one = {m-unit:c for m,c in original.items() if ((m >> shift) & 255) == 1}
        if len(zero)+len(one) != len(original):
            raise ValueError("Unexpected degree in a determinant input")
        transformed.append(add(multiply(zero, denominator), multiply(one, numerator)))
    return transformed


def mixed_radicals(forms, n):
    """Allocate positive terms in each nontrivial radical by finite Cauchy-Schwarz."""
    full = forms[0]
    diagonal, complementary = forms[1:n+1], forms[n+1:2*n+1]
    if any(not p or min(p.values()) <= 0 for p in [full, *diagonal, *complementary]):
        raise ValueError("Indefinite principal determinant")
    crossing = polynomial_product(forms[2*n+1:])
    base = polynomial_product(diagonal)
    need = {m:c-base.get(m,0) for m,c in crossing.items() if c > base.get(m,0)}
    strict = any(c > crossing.get(m,0) for m,c in base.items())
    allocations = 0
    for size in range(1,n+1):
        for chosen in combinations(range(n), size):
            left = polynomial_product(full if i in chosen else diagonal[i] for i in range(n))
            right = polynomial_product(complementary[i] if i in chosen else diagonal[(i+1)%n]
                                       for i in range(n))
            for m in sorted(need, key=lambda key: -need[key]):
                if not need[m]:
                    continue
                pairs = sorted(((isqrt(left[u]*right[2*m-u]), u, 2*m-u) for u in left
                                if 2*m-u in right), reverse=True)
                for _,u,v in pairs:
                    amount = min(need[m], isqrt(left[u]*right[v]))
                    if not amount:
                        continue
                    take = min(left[u], max(1,isqrt(amount**2*left[u]//right[v])))
                    pay = (amount**2 + take-1)//take
                    if pay > right[v]:
                        pay = right[v]
                        take = (amount**2 + pay-1)//pay
                    if take > left[u] or pay > right[v] or take*pay < amount**2:
                        raise ValueError("Invalid allocation of a radical coefficient")
                    left[u] -= take
                    right[v] -= pay
                    need[m] -= amount
                    allocations += 1
                    if not need[m]:
                        break
            if not any(need.values()) and strict:
                return allocations
    raise ValueError("Insufficient radical bound or strict remainder")


def verify_ring(pattern, ring, edge, gain):
    solver = PairCycle(pattern)
    n = len(ring)
    _, gains = setup(pattern)
    if (not 2 <= n <= 6 or len(set(ring)) != n or not set(ring) <= set(solver.indices)
            or edge not in range(n) or gain not in range(gains)):
        raise ValueError("Invalid cycle or crossing pivot")
    edges = tuple(zip(ring,ring[1:] + ring[:1]))
    for i,j in edges:
        solver.edge_minors(i,j)
    forms = [solver.principal(solver.indices), *(solver.principal(solver.without(i)) for i in ring),
             *(solver.principal(solver.without(i,j)) for i,j in edges),
             *(solver.adjugate(i,j) for i,j in edges)]
    # PairCycle packs multilinear powers in four-bit fields. Here each local
    # transformed polynomial has degree at most two per variable. The largest
    # product, including a doubled target exponent, has degree at most 4n.
    def widen(key):
        return sum(((key >> (4*i)) & 15) << (8*i) for i in range(gains))
    wide = [{widen(m):c for m,c in p.items()} for p in forms]
    return mixed_radicals(substitute_crossing(wide, edge, gain, n, gains), n)
