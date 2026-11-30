"""Prove a convex mixture of face growth vectors has a positive coordinate."""
from functools import lru_cache
from itertools import combinations

from portfolio_minors import mixed_minors


def nonnegative_terms(poly, bits, gains):
    """Give a list of strictly positive remainder monomials, or None on failure.

    For each negative monomial search for a pair that dominates it by AM-GM.
    Twice every coefficient is used, so all allocations are exact integers.
    Keep at least half of every positive gain-free coefficient in reserve.
    """
    if not any(c < 0 for c in poly.values()):
        return {m for m,c in poly.items() if c > 0}
    gain_mask = (1 << (bits*gains))-1
    free = {m for m,c in poly.items() if c > 0 and not (m & gain_mask)}
    positive = {m: (c if m in free else 2*c) for m,c in poly.items() if c > 0}

    def is_midpoint(a, b, middle):
        mask = (1 << bits)-1
        while a or b or middle:
            if (a & mask) + (b & mask) != 2*(middle & mask):
                return False
            a, b, middle = a >> bits, b >> bits, middle >> bits
        return True

    for middle,c in poly.items():
        if c >= 0:
            continue
        needed = -2*c
        for a,available in positive.items():
            if a >= middle or available == 0:
                continue
            b = 2*middle-a
            if not positive.get(b) or not is_midpoint(a,b,middle):
                continue
            amount = min(available,positive[b],(needed+1)//2)
            positive[a] -= amount
            positive[b] -= amount
            needed -= 2*amount
            if needed <= 0:
                break
        if needed > 0:
            return None
    return free | {m for m,c in positive.items() if c}


def minimal_masks(masks):
    result = []
    for m in sorted(set(masks), key=int.bit_count):
        if not any(v & m == v for v in result):
            result.append(m)
    return tuple(result)


def stratum_repels(pattern, supports, active):
    """Test all mixtures of these supports whose union of missing species is active."""
    det,bits,gains = mixed_minors(pattern,supports)
    digit = (1 << bits)-1

    @lru_cache(None)
    def required_weights(m):
        m >>= bits*gains
        used, index = 0, 0
        while m:
            if m & digit:
                used |= 1 << index
            m >>= bits
            index += 1
        return used

    @lru_cache(None)
    def certificate(rows, cols, orientation=1):
        if not rows:
            return (0,) if orientation==1 else None
        poly = det(rows,cols)
        if orientation < 0:
            poly = {m:-c for m,c in poly.items()}
        terms = nonnegative_terms(poly,bits,gains)
        if terms is None:
            return None
        return minimal_masks(required_weights(m) for m in terms)

    # A positive-weight family covers every species in 'active' by at least one
    # absence. Its inclusion-minimal covering subfamilies suffice for strictness.
    covers = (0,)
    for i in active:
        choices = [1 << k for k,s in enumerate(supports) if not (s >> i & 1)]
        covers = minimal_masks(m | w for m in covers for w in choices)

    def strictly_positive(terms):
        return terms is not None and all(any(t & m == t for t in terms) for m in covers)

    for size in range(1,len(active)+1):
        for rows in combinations(active,size):
            rest = tuple(j for j in active if j not in rows)
            # Positive cross-column terms allow the usual P-matrix argument on
            # a proper row block. Its principal minors must be strictly positive.
            if all(certificate((i,), (j,)) is not None for i in rows for j in rest):
                if all(strictly_positive(certificate(k,k)) for r in range(1,size+1)
                       for k in combinations(rows,r)):
                    return True
            # A cofactor vector on 'rows' annihilates the chosen columns.
            # If it and every other resulting column are nonnegative, one
            # strict output column suffices because every equilibrium entry is positive.
            for columns in combinations(active,size-1):
                remaining = tuple(j for j in active if j not in columns)
                for direction in (1,-1):
                    if any(certificate(rows[:k]+rows[k+1:],columns,
                                       direction*(-1)**(k+size-1)) is None for k in range(size)):
                        continue
                    outputs = [certificate(rows,columns+(j,),direction) for j in remaining]
                    if all(v is not None for v in outputs):
                        if strictly_positive(tuple(t for v in outputs for t in v)):
                            return True
    return False


def portfolio_repels(pattern,supports):
    """Exact-pattern certificate. Every non-tree gain is strictly positive."""
    n = len(pattern.split("/"))
    full = (1 << n)-1
    supports = sorted(set(supports))
    if not supports or any(not 0 <= s < full for s in supports):
        raise ValueError("Expected nonempty proper-support family")
    for mask in range(1,full+1):
        allowed = tuple(s for s in supports if (full^s) & ~mask == 0)
        active = tuple(i for i in range(n) if any(not (s >> i & 1) for s in allowed))
        if not allowed or sum(1 << i for i in active) != mask:
            continue
        if not stratum_repels(pattern,allowed,active):
            return False
    return True
