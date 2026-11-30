"""Generate linear necessary conditions for a cycle on formal support equilibria.

Rows are targets. See PIVOT-CERTIFICATES.md for sign conventions, equations,
and why satisfiability is necessary for a genuine strict-gain invasion cycle.
"""
from functools import lru_cache
from itertools import combinations
from invasion_query import polynomials, setup, smt_query


ENCODINGS = {"pivot-sign_strict": "q", "pivot-schur_strict": "e",
             "pivot-two_strict": "d", "flux_strict": "v", "flux-schur_strict": "ve"}


def add_constraints(pattern, methods, subpatterns=False, order_sources=None):
    rows = pattern.split("/")
    n = len(rows)
    entries, ng = setup(pattern, subpatterns)
    full = 2**n - 1
    lines = []
    @lru_cache(None)
    def path(j, i, through):
        signs = set()
        if rows[i][j] != "0":
            signs.add(1 if rows[i][j] == "+" else -1)
        for k in range(n):
            if through >> k & 1 and rows[k][j] != "0":
                sign = 1 if rows[k][j] == "+" else -1
                signs.update(sign*t for t in path(k, i, through ^ (1 << k)))
        return signs

    def a(s, i):
        return f"a{s}_{i}"

    def order(x, y, increase, strict=False):
        # A true increase of the unscaled quantity preserves its strictly positive
        # and nonnegative signs across positive, support-dependent denominators.
        if not increase:
            x, y = y, x
        if strict:
            return f"(=> (>= {x} 0) (> {y} 0))"
        return f"(and (=> (> {x} 0) (> {y} 0)) (=> (>= {x} 0) (>= {y} 0)))"

    def equalsign(x, y):
        return f"(and (= (> {x} 0) (> {y} 0)) (= (< {x} 0) (< {y} 0)))"

    if 'q' in methods:
        for s in range(full):
            outside = [i for i in range(n) if not s >> i & 1]
            for j in outside:
                for i in outside:
                    if i == j:
                        continue
                    x, y, t = a(s,i), a(s | (1 << j), i), a(s,j)
                    signs = path(j,i,s)
                    if not signs:
                        lines.append(f"(assert {equalsign(x,y)})")
                        continue
                    lines.append(f"(assert (=> (= {t} 0) {equalsign(x,y)}))")
                    if len(signs) == 1:
                        positive = 1 in signs
                        for rel, inc in [('>',positive),('<',not positive)]:
                            lines.append(f"(assert (=> ({rel} {t} 0) {order(x,y,inc,not subpatterns)}))")
    if any(m in methods for m in "ed"):
        # k-block of the exact invasion numerator is
        # -det(-A_HH) C_ik(H) x*_k, including when its sign depends on gains.
        polys = polynomials(entries)
        @lru_cache(None)
        def coefficient(h,i,j):
            if i == j:
                return -1
            signs = path(j,i,h)
            if not signs or (len(signs) == 1 and not subpatterns):
                return next(iter(signs), 0)
            terms = []
            for (mask,k), v in sorted(polys[h,i].items()):
                if k == j:
                    term = f"z{mask}_{k}"
                    if abs(v) != 1:
                        term = f"(* {abs(v)} {term})"
                    terms.append(f"(- {term})" if v > 0 else term)
            expr = terms[0] if len(terms)==1 else "(+ "+" ".join(terms)+")"
            name = f"c{h}_{i}_{j}"
            lines.append(f"(define-fun {name} () Real {expr})")
            return name

        def compare(s,t,i,rise):
            # Compare rates if i is outside the common residents. A basis
            # containing i has actual rate identically zero. If i is in both
            # bases, compare its two (formal, possibly negative) coordinates.
            h = s & t
            common = bool(h >> i & 1)
            def ordinate(basis):
                if basis >> i & 1:
                    return a(basis ^ (1 << i),i) if common else '0'
                return a(basis,i)
            u,v = ordinate(s),ordinate(t)
            if not rise:
                u,v = v,u
            # An increasing change, including equality, preserves >= and >.
            # A strictly increasing change sends >= to >.
            nonnegative,strict = [],[]
            for j in range(n):
                if not (s ^ t) >> j & 1:
                    continue
                in_t = bool(t >> j & 1)
                val = a((t if in_t else s) ^ (1 << j),j)
                c = coefficient(h & ~(1 << i),i,j)
                sign = 1 if in_t == rise else -1
                if isinstance(c,int):
                    if c == 0:
                        continue
                    pos = c*sign > 0
                    le,lt = ('>=','>') if pos else ('<=','<')
                    nonnegative.append(f"({le} {val} 0)")
                    strict.append(f"({lt} {val} 0)")
                else:
                    pos,neg = ('>','<') if sign > 0 else ('<','>')
                    nonnegative.append(f"(and (=> ({pos} {c} 0) (>= {val} 0)) (=> ({neg} {c} 0) (<= {val} 0)))")
                    strict.append(f"(or (and ({pos} {c} 0) (> {val} 0)) (and ({neg} {c} 0) (< {val} 0)))")
            if not nonnegative:
                return f"(assert {equalsign(u,v)})"
            guard = '(and '+' '.join(nonnegative)+')'
            strong = '(or '+' '.join(strict)+')'
            return f"(assert (=> (and {guard} (>= {u} 0)) (and (>= {v} 0) (=> (or (> {u} 0) {strong}) (> {v} 0)))))"

        maxdiff = 2 if 'd' in methods else 1
        for s,t in combinations(range(full+1),2):
            dist = (s^t).bit_count()
            if dist>maxdiff:
                continue
            for i in range(n):
                if dist==1 and (s^t) >> i & 1:
                    continue
                lines.append(compare(s,t,i,True))
                lines.append(compare(s,t,i,False))
    if 'v' in methods or 'a' in methods:
        # For each arc its absolute gain multiplies the same source coordinate
        # at every formal equilibrium. The images preserve that coordinate's
        # order, even on infeasible bases where coordinates can be negative.
        @lru_cache(None)
        def acyclic(s):
            if not s:
                return True
            return any(all(j == i or not s >> j & 1 or rows[i][j]=='0' for j in range(n))
                       and acyclic(s ^ (1 << i)) for i in range(n) if s >> i & 1)
        for j in range(n):
            bases = [s for s in range(1,full+1) if s >> j & 1]
            for s in bases:
                lines.append(f"(declare-const u{s}_{j} Real)")
                num = a(s ^ (1 << j),j)
                cond = f"(= u{s}_{j} {num})" if acyclic(s) else equalsign(f"u{s}_{j}",num)
                lines.append(f"(assert {cond})")
            lines.append(f"(assert (= u{full}_{j} z0_{j}))")
            for i in range(n):
                sign,mask = entries[i][j]
                if not mask:
                    continue
                g = mask.bit_length()-1
                for s in bases:
                    v=f"v{s}_{g}"
                    lines.append(f"(declare-const {v} Real)")
                    same = equalsign(v,f'u{s}_{j}')
                    if subpatterns:
                        same = f"(ite on{g} {same} (= {v} 0))"
                    lines.append(f"(assert {same})")
                lines.append(f"(assert (= v{full}_{g} z{mask}_{j}))")
                for s,t in combinations(bases,2):
                    if order_sources is not None and not order_sources >> j & 1:
                        continue
                    if 'a' in methods and t!=full:
                        continue
                    for op in ('>','<'):
                        same = f"(= ({op} u{s}_{j} u{t}_{j}) ({op} v{s}_{g} v{t}_{g}))"
                        if subpatterns:
                            same = f"(=> on{g} {same})"
                        lines.append(f"(assert {same})")
        for s in range(1,full+1):
            level_rate={}
            for i in range(n):
                summands=[a(0,i)]
                for j in range(n):
                    sign,mask=entries[i][j]
                    if not sign or not s >> j & 1:
                        continue
                    u = f"v{s}_{mask.bit_length()-1}" if mask else f"u{s}_{j}"
                    summands.append(f"(- {u})" if sign>0 else u)
                ex=summands[0] if len(summands)==1 else "(+ "+" ".join(summands)+")"
                if s >> i & 1:
                    lines.append(f"(assert (= {ex} 0))")
                else:
                    if 'z' in methods:
                        name=f"rate{s}_{i}"
                        lines.append(f"(define-fun {name} () Real {ex})")
                        ex=name
                        level_rate[i]=name
                    cond = f"(= {ex} {a(s,i)})" if acyclic(s) else equalsign(ex,a(s,i))
                    lines.append(f"(assert {cond})")
            if 'z' in methods:
                quantities=[]
                for i in range(n):
                    num=a(s & ~(1<<i),i)
                    value=f"u{s}_{i}" if s>>i&1 else level_rate[i]
                    quantities.append((num,value))
                    # D_s is a sum over vertex-disjoint packs of directed
                    # cycles. All terms are nonnegative and the empty term is 1.
                    if not acyclic(s):
                        lines.append(f"(assert (ite (>= {value} 0) (>= {num} {value}) (<= {num} {value})))")
                if not acyclic(s):
                    for (p,u),(q,v) in combinations(quantities,2):
                        for op in ('<','>'):
                            lines.append(f"(assert (= ({op} {p} {q}) ({op} {u} {v})))")
        if 's' in methods:
            if not subpatterns or 'u' not in methods:
                raise ValueError("Row product comparisons use the optional unit-equilibrium gauge.")
            # Compare positive gains of inputs from different sources in one
            # target row. The full source coordinates are all one in this gauge.
            def val(s,j,mask):
                if not s >> j & 1:
                    return '0'
                return f"v{s}_{mask.bit_length()-1}" if mask else f"u{s}_{j}"
            for i in range(n):
                sources=[(j,mask) for j,(sign,mask) in enumerate(entries[i]) if sign]
                for (j,gj),(k,gk) in combinations(sources,2):
                    g,h=val(full,j,gj),val(full,k,gk)
                    for s in range(1,full):
                        if not s >> j & 1 and not s >> k & 1:
                            continue
                        x,y=val(s,j,0),val(s,k,0)
                        p,q=val(s,j,gj),val(s,k,gk)
                        for delta in (False,True):
                            a,b,c,d=(f"(- {x} 1)",f"(- {y} 1)",f"(- {p} {g})",f"(- {q} {h})") if delta else (x,y,p,q)
                            for op,rev in [('>=','<='),('<=','>=')]:
                                guard=f"(and ({op} {a} {b}) (or (and (>= {g} {h}) ({op} {a} 0)) (and (<= {g} {h}) ({rev} {b} 0))))"
                                lines.append(f"(assert (=> {guard} ({op} {c} {d})))")
    return lines


def query(pattern, methods='q', subpatterns=False):
    base = smt_query(pattern, subpatterns, linear_relaxation=True, scale_level=1, strict_gain=True)
    return base.replace("(check-sat)", "\n".join([*add_constraints(pattern,methods,subpatterns),"(check-sat)"]))
