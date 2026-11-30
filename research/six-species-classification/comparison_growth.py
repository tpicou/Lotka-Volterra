"""Exact sign tests for differences between resident equilibria and an occupation mean."""
from functools import lru_cache, reduce
from itertools import combinations, permutations, product
from operator import or_


# One bit each for negative, zero, and positive possibilities.
NEG, ZERO, POS, ANY = 1, 2, 4, 7
SIGN = (NEG, ZERO, POS)
SPECIES = range(6)
COORDS = range(12)
FULL = 63


def coordinate_planes():
    """Bitsets over all ternary sign vectors, indexed by twelve base-three digits."""
    result = []
    for i in COORDS:
        width = 3**i
        positive = ((1 << width)-1) << width
        negative = positive << width
        period = 3*width
        for _ in range(i+1,12):
            positive |= (positive << period) | (positive << (2*period))
            negative |= (negative << period) | (negative << (2*period))
            period *= 3
        result.append((negative,positive))
    return result


@lru_cache(None)
def ternary_universe():
    return coordinate_planes(), (1 << (3**12))-1


def parity(indices):
    return (-1)**sum(a>b for k,a in enumerate(indices) for b in indices[k+1:])


def basis_signs(a, rows):
    """All possible signs of the 6-row minor of the stacked matrix [I; A]."""
    unit = tuple(i for i in rows if i < 6)
    source = tuple(i-6 for i in rows if i >= 6)
    columns = tuple(i for i in SPECIES if i not in unit)
    orientation = parity(unit+columns)
    if source == columns:
        return {orientation * (-1)**len(columns)}
    signs = set()
    for order in permutations(columns):
        value = orientation*parity(order)
        for i,j in zip(source,order):
            value *= a[i][j]
        if value:
            signs.add(value)
    if len(signs) > 1:
        signs.add(0)
    return signs or {0}


def normalized_basis(matrix, rows):
    """Remove fixed signs and the common positive monomial after diagonal normalization."""
    unit = tuple(i for i in rows if i < 6)
    source = tuple(i-6 for i in rows if i >= 6)
    columns = tuple(i for i in SPECIES if i not in unit)
    terms = []
    for order in permutations(columns):
        sign = parity(unit+columns)*parity(order)
        monomial = 0
        for i,j in zip(source,order):
            sign *= matrix[i][j]
            if i != j:
                monomial |= 1 << (6*i+j)
        if sign:
            terms.append((monomial,sign))
    if not terms:
        return (),0
    common = reduce(int.__and__,(m for m,_ in terms))
    terms = sorted((m^common,d) for m,d in terms)
    orientation = terms[0][1]
    return tuple((m,d*orientation) for m,d in terms),orientation


def label_domain(matrix, split=None):
    """Keep each ternary vector satisfying the signed seven-row dependencies."""
    signs = {rows:basis_signs(matrix,rows) for rows in combinations(COORDS,6)}
    if split is not None:
        mode,basis,value = split
        if (mode not in {"D","L"} or tuple(sorted(set(basis))) != basis or len(basis) != 6
                or any(i not in COORDS for i in basis) or value not in (-1,0,1)):
            raise ValueError("Malformed shared-minor split")
        if len(signs[basis]) == 1:
            raise ValueError("Expected a mixed-sign minor")
        if mode == "D":
            signs[basis] = {value}
        else:
            chosen,_ = normalized_basis(matrix,basis)
            for rows in signs:
                key,orientation = normalized_basis(matrix,rows)
                if key == chosen:
                    signs[rows] = {orientation*value}
    planes, valid = ternary_universe()
    for chart in combinations(COORDS,7):
        positive = negative = uncertain = 0
        for j,i in enumerate(chart):
            allowed = signs[chart[:j]+chart[j+1:]]
            minus,plus = planes[i]
            if len(allowed) > 1:
                uncertain |= minus | plus
            elif allowed != {0}:
                if next(iter(allowed)) * (-1)**j < 0:
                    plus,minus = minus,plus
                positive |= plus
                negative |= minus
        # A sum with a single strict sign and no ambiguity cannot equal zero.
        valid &= ~((positive ^ negative) & ~uncertain)
    return valid


def compact_planes(valid):
    """Use one bit per surviving label for the subsequent comparison tests."""
    size = valid.bit_count()
    arrays = [[bytearray((size+7)//8) for _ in range(3)] for _ in COORDS]
    labels = valid.to_bytes((3**12+7)//8,"little")
    lookup = tuple(tuple(k for k in range(8) if byte >> k & 1) for byte in range(256))
    index = 0
    for block,byte in enumerate(labels):
        for k in lookup[byte]:
            label = 8*block+k
            mask = 1 << (index % 8)
            for array in arrays:
                label,code = divmod(label,3)
                # Ternary digits 0,1,2 denote zero, positive and negative.
                array[(code+1)%3][index//8] |= mask
            index += 1
    return tuple(tuple(int.from_bytes(row,"little") for row in array) for array in arrays), (1<<size)-1


@lru_cache(None)
def difference(left, right, delta):
    """Restrict the signs of a,b,a-b by their one-dimensional order."""
    result = [0,0,0]
    for a,b,c in product(range(3), repeat=3):
        if not (left & (1<<a) and right & (1<<b) and delta & (1<<c)):
            continue
        if (a == b and a != 1) or c == 1+(a>b)-(a<b):
            for j,t in enumerate((a,b,c)):
                result[j] |= 1 << t
    return result


def submasks(mask):
    current = mask
    while True:
        yield current
        if not current:
            return
        current = (current-1) & mask


class ComparisonGrowth:
    def __init__(self, pattern, split=None):
        matrix = tuple(tuple({"+":1,"-":-1,"0":0}[c] for c in row) for row in pattern.split("/"))
        if len(matrix) != 6 or any(len(row) != 6 or row[i] != -1 for i,row in enumerate(matrix)):
            raise ValueError("Expected a six-species interaction pattern with negative diagonal")
        self.states,self.all = compact_planes(label_domain(matrix,split))
        self.union = tuple(tuple(reduce(or_,(m for j,m in enumerate(planes) if v >> j & 1),0)
                                 for v in range(8)) for planes in self.states)
        self.node = lru_cache(24000)(self.node)
        self.pair = lru_cache(16000)(self.pair)

    def node(self, support, present, unique, negative, high, low):
        labels = self.all
        for i in SPECIES:
            bit = 1<<i
            if not support & bit:
                labels &= self.union[i][NEG if present & bit else ZERO]
            elif not present & bit or unique & bit:
                labels &= self.union[i][POS]
            if support & bit:
                labels &= self.union[6+i][POS if negative & bit else ZERO]
            elif high[i] >> support & 1:
                labels &= self.union[6+i][POS]
            elif low[i] >> support & 1 and not negative & bit:
                labels &= self.union[6+i][NEG|ZERO]
        return labels

    def pair(self, s, t, high, low):
        labels = self.all
        for i in SPECIES:
            left, right = bool(s >> i & 1), bool(t >> i & 1)
            if not (left and right):
                labels &= self.union[i][1 << (1+int(left)-int(right))]
            a = ZERO if left else POS if high[i] >> s & 1 else NEG|ZERO if low[i] >> s & 1 else ANY
            b = ZERO if right else POS if high[i] >> t & 1 else NEG|ZERO if low[i] >> t & 1 else ANY
            labels &= self.union[6+i][difference(a,b,ANY)[2]]
        return labels

    def possible(self, nodes, pairs, links):
        while True:
            previous = tuple(nodes),tuple(pairs)
            for i in COORDS:
                minus,_,plus = self.states[i]
                # Each of the first n-1 vectors has positive mass. Their sum is zero.
                for k in range(len(nodes)-1):
                    others = nodes[:k]+nodes[k+1:-1]
                    if not any(x & plus for x in others):
                        nodes[k] &= ~minus
                    if not any(x & minus for x in others):
                        nodes[k] &= ~plus
                planes = self.states[i]
                marginal = [sum(1 << j for j,plane in enumerate(planes) if x & plane) for x in nodes]
                for k,(a,b) in enumerate(links):
                    d = sum(1 << j for j,plane in enumerate(planes) if pairs[k] & plane)
                    aa,bb,dd = difference(marginal[a],marginal[b],d)
                    nodes[a] &= self.union[i][aa]
                    nodes[b] &= self.union[i][bb]
                    pairs[k] &= self.union[i][dd]
                    marginal[a],marginal[b] = aa,bb
            if not all(nodes) or not all(pairs):
                return False
            if previous == (tuple(nodes),tuple(pairs)):
                return True

    def excludes(self, active, residents, high, low):
        high, low = tuple(high),tuple(low)
        present = reduce(or_,active)
        common = reduce(int.__and__,active)
        unique = sum(1 << i for i in SPECIES if len(active)>1 and sum(s>>i & 1 for s in active)==1)
        supports = (*active,FULL)
        links = tuple(combinations(range(len(supports)),2))
        fixed = [self.pair(supports[a],supports[b],high,low) for a,b in links]
        if not all(fixed):
            return True
        # Each remaining species has either zero or strictly negative mean growth.
        for negative in submasks(FULL & ~(residents | common)):
            nodes = [self.node(s,present,unique&s,negative,high,low) for s in active]
            nodes.append(self.node(FULL,present,0,negative,high,low))
            if all(nodes) and self.possible(nodes,fixed.copy(),links):
                return False
        return True
