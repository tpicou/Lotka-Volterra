"""Replay explicit signed cofactor certificates on the actual bordered growth vectors."""
from collections import defaultdict
from functools import lru_cache
from itertools import permutations, product
import json
from pathlib import Path

from invasion_query import polynomials, setup


ALL_SIGNS = frozenset((-1,0,1))
NONNEGATIVE = frozenset((0,1))
NONPOSITIVE = frozenset((-1,0))


def shifted(left, right):
    return tuple(a+b for a,b in zip(left,right))


def add_signs(left, right):
    result = set()
    for a,b in product(left,right):
        if a*b < 0:
            return ALL_SIGNS
        result.add(a or b)
    return result


class SignedMinors:
    def __init__(self, pattern, high, low, hint):
        matrix, gains = setup(pattern)
        anchor, flipped = hint["anchor"],hint["flip"]
        self.zero = (0,)*(gains+6)
        self.possibly_zero = [gains+j for j in range(6) if flipped >> j & 1]
        self.high,self.low = high,low
        self.forms = defaultdict(dict)
        for resident_source, forms in ((True,polynomials(matrix)),(False,polynomials(matrix,True))):
            for (s,i),coefficients in forms.items():
                for (mask,j),c in coefficients.items():
                    if bool(anchor >> j & 1) == resident_source:
                        powers = tuple((mask >> t) & 1 for t in range(gains))
                        powers += tuple(int(k == j) for k in range(6))
                        self.forms[i,s][powers] = -c if flipped >> j & 1 else c
        self.determinant = lru_cache(None)(self.determinant)
        self.extra = {}
        for rows,columns,orientation,multipliers in hint["identities"]:
            rows, columns = tuple(rows),tuple(columns)
            if (orientation not in (-1,1) or tuple(sorted(set(rows))) != rows
                    or tuple(sorted(set(columns))) != columns or len(rows) != len(columns)
                    or any(i not in range(6) for i in rows) or any(s not in range(63) for s in columns)):
                raise ValueError("Malformed determinant identity")
            residual = {m:orientation*c for m,c in self.determinant(rows,columns).items()}
            strict = False
            for s,i,shift,coefficient in multipliers:
                if (s not in range(63) or i not in range(6) or s >> i & 1 or
                        not (high[i] | low[i]) >> s & 1 or type(coefficient) is not int or coefficient <= 0
                        or not isinstance(shift,str) or len(shift) != len(self.zero)
                        or any(digit not in "0123456789abcdef" for digit in shift)):
                    raise ValueError("Invalid multiplier on a cycle inequality")
                powers = tuple(int(x,16) for x in shift)
                positive = bool(high[i] >> s & 1)
                strict |= positive and self.strict_monomial(powers)
                for m,c in self.forms[i,s].items():
                    key = shifted(m,powers)
                    residual[key] = residual.get(key,0) - coefficient*(c if positive else -c)
            if any(c < 0 for c in residual.values()):
                raise ValueError("Signed minor has a negative residual coefficient")
            strict |= any(c > 0 and self.strict_monomial(m) for m,c in residual.items())
            allowed = {orientation} if strict else {0,orientation}
            key = rows,columns
            self.extra[key] = self.extra.get(key,ALL_SIGNS) & allowed
        self.signs = lru_cache(None)(self.signs)

    def strict_monomial(self, powers):
        return all(powers[j] == 0 for j in self.possibly_zero)

    def determinant(self, rows, columns):
        """Leibniz expansion with an ordinary exponent vector for each monomial."""
        result = defaultdict(int)
        for order in permutations(range(len(rows))):
            inversions = sum(a>b for j,a in enumerate(order) for b in order[j+1:])
            terms = {self.zero:(-1)**inversions}
            for i,j in zip(rows,order):
                merged = defaultdict(int)
                for power,c in terms.items():
                    for m,v in self.forms[i,columns[j]].items():
                        merged[shifted(power,m)] += c*v
                terms = merged
            for power,c in terms.items():
                result[power] += c
        return {m:c for m,c in result.items() if c}

    def signs(self, rows, columns):
        poly = self.determinant(rows,columns)
        if not poly:
            return {0}
        allowed = self.extra.get((rows,columns),ALL_SIGNS)
        for orientation in (-1,1):
            if all(orientation*c > 0 for c in poly.values()):
                allowed = allowed & ({orientation} if any(self.strict_monomial(m) for m in poly)
                                     else {0,orientation})
        if len(rows) == 1:
            i,s = rows[0],columns[0]
            if self.high[i] >> s & 1:
                allowed = allowed & {1}
            if self.low[i] >> s & 1:
                allowed = allowed & NONPOSITIVE
        elif len(rows) > 1:
            for t,i in enumerate(rows):
                combined = {0}
                for j,s in enumerate(columns):
                    entry = self.signs((i,),(s,))
                    minor = self.signs(rows[:t]+rows[t+1:],columns[:j]+columns[j+1:])
                    combined = add_signs(combined,{(-1)**(t+j)*a*b for a in entry for b in minor})
                allowed = allowed & combined
        if not allowed:
            raise ValueError("Inconsistent determinant sign proof")
        return allowed

    def check(self, vertices, hint):
        rows,columns = tuple(hint["rows"]),tuple(hint["columns"])
        orientation,strict = hint["orientation"],hint["strict"]
        if (orientation not in (-1,1) or len(rows) != len(columns)+1 or not rows
                or tuple(sorted(set(rows))) != rows or any(i not in range(6) for i in rows)
                or tuple(sorted(set(columns))) != columns or not set(columns) <= set(vertices)
                or strict not in set(vertices)-set(columns)):
            raise ValueError("Malformed cofactor witness")
        for k in range(len(rows)):
            values = self.signs(rows[:k]+rows[k+1:],columns)
            if any(orientation*(-1)**(k+len(rows)-1)*s < 0 for s in values):
                raise ValueError("Cofactor multiplier may be negative")
        for v in vertices:
            if v in columns:
                continue
            sign = orientation*(-1)**sum(s > v for s in columns)
            values = {sign*s for s in self.signs(rows,tuple(sorted((*columns,v))))}
            if not values <= NONNEGATIVE or (v == strict and values != {1}):
                raise ValueError("Cofactor output fails the required sign")


class ConditionalCofactors:
    def __init__(self, pattern, key, source=None):
        data = Path(source) if source is not None else Path(__file__).with_name("conditional-minor-identities.jsonl")
        records = [q for line in data.read_text(encoding="ascii").splitlines() for q in [json.loads(line)]
                   if (int(q["support_hex"],16),int(q["negative_hex"],16)) == key]
        if len(records) != 1:
            raise ValueError("Expected one conditional minor certificate per class")
        self.pattern = pattern
        self.hints = defaultdict(list)
        for hint in records[0]["hints"]:
            self.hints[hint["cycle"],tuple(hint["active"])].append(hint)
        self.used = set()

    def check(self, index, vertices, record):
        key = index,vertices
        hints = self.hints.get(key)
        if not hints:
            return False
        cycle, high, low = record
        anchors = {h["anchor"] for h in hints}
        if len(anchors) != 1:
            raise ValueError("Expected a common signed anchor")
        anchor = anchors.pop()
        basis_types = {h.get("basis","feasible") for h in hints}
        if len(basis_types) != 1 or not basis_types <= {"feasible","formal"} or anchor not in range(64):
            raise ValueError("Unknown coordinate basis")
        formal = basis_types == {"formal"}
        if not formal and anchor != 63 and not cycle >> anchor & 1:
            raise ValueError("A feasible anchor must appear on the cycle")
        # A resident source at a formal anchor has the sign of its invasion
        # rate on deleting it, by the positive principal determinant ratio.
        tests = {i:anchor & ~(1 << i) for i in range(6)
                 if anchor != 63 and (formal or not anchor >> i & 1)}
        unknown = [i for i,s in tests.items() if not (high[i] | low[i]) >> s & 1]
        negative = sum(1 << i for i,s in tests.items() if low[i] >> s & 1)
        expected = {negative | sum(t << i for i,t in zip(unknown,bits))
                    for bits in product((0,1),repeat=len(unknown))}
        if len(hints) != len(expected) or {h["flip"] for h in hints} != expected:
            raise ValueError("Incomplete split on signed coordinates")
        for hint in hints:
            h,l = list(high),list(low)
            for i in unknown:
                (l if hint["flip"] >> i & 1 else h)[i] |= 1 << tests[i]
            SignedMinors(self.pattern,h,l,hint).check(vertices,hint)
        self.used.add(key)
        return True
