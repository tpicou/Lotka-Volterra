"""Certify nonnegative mixed minors by comparing groups of occupation monomials."""
from collections import defaultdict
from itertools import combinations

from portfolio_minors import mixed_minors


def separate(poly, bits, gains):
    """Use six-bit exponent fields, wide enough for degree-twelve products."""
    old_digit = (1 << bits) - 1
    gain_mask = (1 << (bits * gains)) - 1
    encodings = {}

    def widen(packed):
        if packed not in encodings:
            value, shift, work = 0, 0, packed
            while work:
                value |= (work & old_digit) << shift
                work >>= bits
                shift += 6
            encodings[packed] = value
        return encodings[packed]

    groups = defaultdict(dict)
    original = {}
    for monomial, coefficient in poly.items():
        mass = widen(monomial >> (bits * gains))
        gain = widen(monomial & gain_mask)
        groups[mass][gain] = coefficient
        original[mass, gain] = monomial
    return groups, original


def discriminant_terms(poly, bits, gains):
    """Return strict remainder terms after certification, or None if it fails."""
    if all(c > 0 for c in poly.values()):
        return set(poly)
    groups, original = separate(poly, bits, gains)
    bad = {q: {m: -c for m, c in coefficients.items() if c < 0}
           for q, coefficients in groups.items() if min(coefficients.values()) < 0}
    positive = {q for q in groups if q not in bad}
    # B occupies one mass exponent. For each pair in N², the matching
    # mass coefficient of A is then fixed. Empty choices fail immediately.
    q0 = next(iter(bad))
    for center in sorted(positive):
        if 2*q0-center not in positive:
            continue
        partners = {s+t-center for s in bad for t in bad}
        if center in partners or not partners <= positive:
            continue
        squares = defaultdict(lambda: defaultdict(int))
        for s, left in bad.items():
            for t, right in bad.items():
                bound = squares[s+t-center]
                for i, a in left.items():
                    for j, b in right.items():
                        bound[i+j] += a*b
        reserve = defaultdict(set)
        center_poly = groups[center]
        for partner, required in squares.items():
            other = groups[partner]
            for index, need in required.items():
                # Every coefficient outside the support of N² is already nonnegative.
                pairs = [(m, index-m) for m in other if index-m in center_poly]
                if 4*sum(other[m]*center_poly[n] for m, n in pairs) < need:
                    break
                reserve[partner].update(m for m, n in pairs)
                reserve[center].update(n for m, n in pairs)
            else:
                continue
            break
        else:
            return {original[q,m] for q, coeff in groups.items() for m,c in coeff.items()
                    if c > 0 and m not in reserve[q]}
    return None


def all_principal(pattern, supports):
    """Nonnegative principal minors and strict active determinant on every support stratum."""
    supports = tuple(sorted(set(supports)))
    determinant, bits, gains = mixed_minors(pattern, supports)
    n = len(pattern.split("/"))
    digit = (1 << bits)-1
    strict = {}
    stats = [0, 0]
    for size in range(1, n+1):
        for rows in combinations(range(n), size):
            poly = determinant(rows, rows)
            terms = discriminant_terms(poly, bits, gains)
            if terms is None:
                return False, (rows, "uncertified")
            stats[bool(any(c < 0 for c in poly.values()))] += 1
            strict[rows] = {sum(1 << j for j in range(len(supports))
                                if (e >> (bits*(gains+j))) & digit) for e in terms}

    for mask in range(1, 1 << len(supports)):
        active = tuple(i for i in range(n) if any(
            mask >> j & 1 and not (s >> i & 1) for j,s in enumerate(supports)))
        if not all(any(needed & mask == needed for needed in strict[sub]) for size in range(1,len(active)+1) for sub in combinations(active,size)):
            return False, (active, "no strict remainder", mask)
    return True, stats
