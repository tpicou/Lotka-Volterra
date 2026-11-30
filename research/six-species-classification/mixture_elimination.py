"""Exact elimination on the nonempty strata of a hypothetical nonpositive mixture."""
from functools import lru_cache, reduce
from itertools import combinations, product
from operator import or_

from growth_elimination import GrowthElimination
from invasion_query import setup
from portfolio_minors import portfolio_minors
from portfolio_repulsion import portfolio_repels
from principal_signs import PrincipalSigns
from row_dual import parse_scope_field


class MixtureElimination:
    def __init__(self, pattern):
        self.gains = setup(pattern)[1]
        self.gauge = lru_cache(maxsize=18)(
            lambda support, flipped: GrowthElimination(pattern, support, flipped))
        self.portfolio = lru_cache(maxsize=512)(
            lambda vertices: portfolio_minors(pattern, vertices) or portfolio_repels(pattern, vertices))

    def nonpositive_rows(self, solver, vertices):
        """Encode minus the mixture of bordered numerators in each species row."""
        result = []
        for i in range(6):
            columns = [[] for _ in range(6)]
            for t, support in enumerate(vertices):
                if support >> i & 1:
                    continue
                # Positive mixture weights are fresh polynomial variables. Four bits
                # per exponent cover a starting row and all four elimination steps.
                weight = 1 << (4*(self.gains+t))
                row = solver.data[solver.base[i, support, False]]
                for j, poly in enumerate(row):
                    columns[j].extend((m+weight, c) for m,c in poly)
            result.append(solver.register(tuple(tuple(sorted(col)) for col in columns)))
        return result

    def excludes(self, vertices, record):
        if self.portfolio(vertices):
            return True
        cycle, high, low = record
        for i in range(6):
            absent = [s for s in vertices if not s >> i & 1]
            if absent and all(high[i] >> s & 1 for s in absent):
                return True
        anchors = [63] + [s for s in range(1,63) if cycle >> s & 1]
        for anchor in anchors:
            missing = [i for i in range(6) if not anchor >> i & 1]
            unknown = [i for i in missing if not (high[i] | low[i]) >> anchor & 1]
            if len(unknown) > 2:
                continue
            negative = sum(1 << i for i in missing if low[i] >> anchor & 1)
            for assignment in product((0,1), repeat=len(unknown)):
                flipped = negative | sum(v << i for i,v in zip(unknown,assignment))
                h, l = list(high), list(low)
                for i in unknown:
                    (l if flipped >> i & 1 else h)[i] |= 1 << anchor
                solver = self.gauge(anchor, flipped)
                extra = self.nonpositive_rows(solver, vertices)
                if not solver.inconsistent(h, l, 2400, 63 ^ flipped, extra):
                    break
            else:
                return True
        return False

    def check_component(self, mask, record, conditional=None, index=None):
        vertices = tuple(s for s in range(1,63) if mask >> s & 1)
        if self.portfolio(vertices):
            return
        for size in range(1,len(vertices)+1):
            for active in combinations(vertices,size):
                if not self.excludes(active,record) and not (conditional and conditional.check(index,active,record)):
                    raise ValueError(f"Unexcluded nonpositive mixture on {active}")


def check_mixtures(pattern, field, conditional=None, solver=None, record_filter=None):
    records = parse_scope_field(field)
    if not records:
        raise ValueError("Expected a nonempty list of cycles")
    if solver is None:
        solver = MixtureElimination(pattern)
    indexed = list(enumerate(records))
    if conditional is not None:
        signs = PrincipalSigns(pattern)
        indexed = [(k,(scope,*out)) for k,(scope,h,l) in indexed
                   if (out := signs.propagate(h,l)) is not None]
    if record_filter is not None:
        indexed = [(k,record) for k,record in indexed if record_filter(k,record)]
    for index,(cycle,high,low) in indexed:
        vertices = [s for s in range(1,63) if cycle >> s & 1]
        if sum(1 << s for s in vertices) != cycle or reduce(or_,vertices,0) != 63:
            raise ValueError("Invalid or proper-face cycle")
        compatible = [other for _,(other,h,l) in indexed
                      if not any(a & b or c & d for a,b,c,d in zip(high,l,low,h))]
        component = cycle
        while True:
            enlarged = reduce(or_, (v for v in compatible if v & component), component)
            if enlarged == component:
                break
            component = enlarged
        solver.check_component(component, (cycle,high,low),conditional,index)
    if conditional is not None and conditional.used != set(conditional.hints):
        raise ValueError("Unused conditional cofactor witness")
