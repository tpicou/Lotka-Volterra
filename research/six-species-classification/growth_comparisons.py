"""Necessary multiplicative comparisons between positive equilibrium coordinates."""
from invasion_query import setup, polynomials
from portfolio_repulsion import nonnegative_terms


def product(a,b):
    result = {}
    for m,c in a.items():
        for k,v in b.items():
            result[m+k] = result.get(m+k,0)+c*v
    return {m:c for m,c in result.items() if c}


class GrowthComparisons:
    def __init__(self, pattern):
        entries,self.gains = setup(pattern)
        self.n = len(entries)
        self.bits = self.n.bit_length()
        self.routes = {}
        self.impossible = set()
        shrink = lambda p: tuple(sorted((m,c) for m,c in p.items() if c))
        pack = lambda m: sum(1 << (self.bits*k) for k in range(self.gains) if m>>k&1)
        for (s,i),parts in polynomials(entries).items():
            for high in (False,True):
                term = [{} for _ in range(self.n)]
                for (m,j),c in parts.items():
                    term[j][pack(m)] = c if high else -c
                # Actual growth must be positive on a high literal and
                # nonpositive on a low one, hence its sign-adjusted form is >=0.
                could_gain = [j for j,p in enumerate(term) if any(c>0 for c in p.values())]
                literal = (s,i,high)
                self.routes[literal] = []
                if not could_gain:
                    if high or any(term):self.impossible.add(literal)
                    continue
                if len(could_gain)!=1:continue
                j = could_gain[0]
                for t,p in enumerate(term):
                    if j==t or not p:continue
                    # All other columns are nonpositive so d*z_t <= n*z_j.
                    # The numerator is positive whenever the literal holds.
                    d, num = shrink({m:-c for m,c in p.items()}),shrink(term[j])
                    self.routes[literal].append((j,t,num,d,high))
        self.cache = {}

    def inconsistent(self, high_masks, low_masks, limit=900):
        graph = [set() for _ in range(self.n)]
        for high, masks in ((True,high_masks),(False,low_masks)):
            for i, v in enumerate(masks):
                while v:
                    b = v & -v
                    key = (b.bit_length()-1,i,high)
                    if key in self.impossible:return True
                    for j,t,num,den,h in self.routes.get(key,()):
                        graph[j].add((t,num,den,h))
                    v ^= b
        steps = 0
        def visit(start,at,seen,path,maximum):
            nonlocal steps
            for t,num,den,hi in sorted(graph[at]):
                if t < start:continue
                extended=path+[(num,den,hi)]
                if t==start:
                    if len(extended)!=maximum:continue
                    steps+=1
                    key=tuple(sorted(extended))
                    if key not in self.cache:self.cache[key]=self.reject_cycle(key)
                    if self.cache[key]:return True
                    if steps>=limit:return False
                elif t not in seen and len(extended)<maximum:
                    if visit(start,t,seen|{t},extended,maximum):return True
                    if steps>=limit:return False
            return False
        for size in range(2,self.n+1):
            for start in range(self.n):
                if visit(start,start,{start},[],size):return True
                if steps>=limit:return False
        return False

    def reject_cycle(self,edges):
        left = {0:1}
        for _,d,_ in edges:left=product(left,dict(d))
        for positive_part in (False,True):
            right={0:1}
            for v,_,_ in edges:
                right=product(right,{m:c for m,c in v if not positive_part or c>0})
            diff=dict(left)
            for m,c in right.items():diff[m]=diff.get(m,0)-c
            terms=nonnegative_terms(diff,self.bits,self.gains)
            if terms is not None and (terms or any(high for _,_,high in edges)):return True
        return False
