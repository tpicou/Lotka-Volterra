"""Exact polynomial elimination in the inequalities of a proposed invasion cycle."""
from functools import lru_cache
from itertools import product

from invasion_query import polynomials, setup


class GrowthElimination:
    """A row represents R(g) y >= 0, strictly for a positive growth literal."""

    def __init__(self, pattern, anchor=None, flipped=0):
        entries, gains = setup(pattern)
        self.n = len(entries)
        self.base = {}
        self.data = []
        self.positive = []
        self.negative = []
        self.present = []
        self.row_ids = {}

        # At most four elimination steps, always paired with an original row.
        # Each original exponent is at most one, so four bits per gain suffice.
        def pack(mask):
            return sum(1 << (4*k) for k in range(gains) if mask >> k & 1)

        intrinsic = polynomials(entries, intrinsic=True) if anchor is not None else {}
        for (support, species), terms in polynomials(entries).items():
            if anchor is not None:
                terms = {key:-c if flipped >> key[1] & 1 else c
                         for key,c in terms.items() if anchor >> key[1] & 1}
                terms.update({key:-c if flipped >> key[1] & 1 else c
                              for key,c in intrinsic[support,species].items()
                              if not (anchor >> key[1] & 1)})
            for high in (False, True):
                row = [[] for _ in entries]
                for (mask,j), coefficient in terms.items():
                    if coefficient:
                        row[j].append((pack(mask), coefficient if high else -coefficient))
                self.base[species,support,high] = self.register(tuple(tuple(sorted(p)) for p in row))

        # Cache per realization pattern and coordinate gauge.
        self.eliminate = lru_cache(maxsize=12000)(self.eliminate)

    def register(self, row):
        if row not in self.row_ids:
            self.row_ids[row] = len(self.data)
            self.data.append(row)
            self.positive.append(sum(1 << j for j,p in enumerate(row) if any(c > 0 for _,c in p)))
            self.negative.append(sum(1 << j for j,p in enumerate(row) if p and all(c < 0 for _,c in p)))
            self.present.append(sum(1 << j for j,p in enumerate(row) if p))
        return self.row_ids[row]

    def eliminate(self, first, second, pivot):
        left = self.data[first]
        right = self.data[second]
        multiplier_left = tuple((m,-c) for m,c in right[pivot])
        multiplier_right = tuple((m,c) for m,c in left[pivot] if c > 0)
        removed_negative = any(c < 0 for _,c in left[pivot])
        result = []
        for j in range(self.n):
            if j == pivot:
                result.append(())
                continue
            # Replace the first pivot by its positive part. Both multipliers
            # are then strictly positive and their weighted sum cancels it.
            coefficients = {}
            for multiplier, terms in ((multiplier_left,left[j]), (multiplier_right,right[j])):
                for m,c in multiplier:
                    for k,d in terms:
                        coefficients[m+k] = coefficients.get(m+k,0) + c*d
            result.append(tuple(sorted((m,c) for m,c in coefficients.items() if c)))
        return self.register(tuple(result)), removed_negative

    def inconsistent(self, high, low, budget=3800, positive_coordinates=None, nonnegative_rows=()):
        if positive_coordinates is None:
            positive_coordinates = (1 << self.n)-1
        rows = dict.fromkeys(nonnegative_rows, False)
        for strict, masks in ((False,low), (True,high)):
            for i, mask in enumerate(masks):
                while mask:
                    bit = mask & -mask
                    support = bit.bit_length()-1
                    mask ^= bit
                    row = self.base.get((i,support,strict))
                    if row is not None:
                        rows[row] = rows.get(row,False) or strict

        def contradicts(row, strict):
            return not self.positive[row] and (strict or self.present[row] & positive_coordinates)

        if any(contradicts(row,strict) for row,strict in rows.items()):
            return True
        candidates = [[row for row in rows if self.negative[row] >> i & 1] for i in range(self.n)]
        pending = sorted((self.positive[row].bit_count(),row,strict)
                         for row,strict in rows.items() if self.positive[row] and self.negative[row])
        visited = set()
        for depth in range(1,5):
            next_level = []
            for _,left,strict in pending:
                if (left,strict) in visited:
                    continue
                visited.add((left,strict))
                positive = self.positive[left]
                for j in range(self.n):
                    if not positive >> j & 1:
                        continue
                    def priority(right):
                        additional = self.positive[right] & ~positive
                        return additional.bit_count(), self.positive[right].bit_count(), right
                    for right in sorted(candidates[j], key=priority):
                        if depth > 1 and self.positive[right] & ~positive:
                            continue
                        budget -= 1
                        if budget < 0:
                            return False
                        result, removed = self.eliminate(left,right,j)
                        is_strict = strict or rows[right] or (removed and bool(positive_coordinates >> j & 1))
                        if contradicts(result,is_strict):
                            return True
                        if self.positive[result].bit_count() < positive.bit_count():
                            next_level.append((self.positive[result].bit_count(),result,is_strict))
            pending = sorted(next_level)
        return False


class AnchoredElimination:
    """Try a signed coordinate system at each feasible vertex of the cycle."""

    def __init__(self, pattern):
        self.gauge = lru_cache(maxsize=18)(
            lambda anchor,flipped: GrowthElimination(pattern,anchor,flipped))

    def inconsistent(self, scope, high, low):
        choices = []
        for support in range(1,63):
            if not scope >> support & 1:
                continue
            missing = [i for i in range(6) if not (support >> i & 1)]
            unknown = [i for i in missing if not ((high[i] | low[i]) >> support & 1)]
            negative = sum(1 << i for i in missing if low[i] >> support & 1)
            choices.append(((len(unknown),len(missing),support),support,missing,unknown,negative))
        for _, support, missing, unknown, negative in sorted(choices):
            if len(unknown) > 3:
                continue
            for assignment in product((0,1), repeat=len(unknown)):
                flipped = negative | sum(v << i for i,v in zip(unknown,assignment))
                h, l = high[:], low[:]
                for i in unknown:
                    (l if flipped >> i & 1 else h)[i] |= 1 << support
                positive = support | sum(1 << i for i in missing if not (flipped >> i & 1))
                if not self.gauge(support,flipped).inconsistent(h,l,2400,positive):
                    break
            else:
                # Every assignment of the remaining signs was contradicted.
                return True
        return False
