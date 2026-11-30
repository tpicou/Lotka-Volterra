"""A rational linear relaxation of a saturated equilibrium mixture with shared abundance orders."""
from itertools import combinations, product
from functools import reduce
from operator import or_

BAR = 64


def term(op, *items):
    return "(" + " ".join((op, *items)) + ")"


def any_of(items):
    items = list(items)
    return term("or", *items) if items else "false"


def ordered_query(pattern, vertices, record, extra=False, projections=False, feasibility_only=False, log_scales=False):
    """Every realized cycle (feasibility mode) or saturated mixture gives an assignment."""
    cycle, high, low = record
    rows = pattern.split("/")
    if len(rows) != 6 or any(len(row) != 6 or row[i] != "-" for i,row in enumerate(rows)):
        raise ValueError("Expected a six-species system with negative diagonal")
    if not vertices:
        raise ValueError("Expected a nonempty mixture")
    nodes = set(vertices) | {s for s in range(1,63) if cycle >> s & 1} | {0,63}
    if not feasibility_only:
        nodes.add(BAR)
    if extra:
        # The sign of each resident abundance at S is the bordered-invasion
        # sign for that resident at S minus itself, by positive principal minors.
        nodes |= {s for s in range(1,63)
                  if all(high[i] >> (s ^ (1 << i)) & 1 for i in range(6) if s >> i & 1)}
    nodes = sorted(nodes)
    carrier = reduce(or_,vertices)
    lines = ["(set-logic QF_LRA)"]

    def require(expression):
        lines.append(term("assert", expression))

    def variable(name, sort):
        lines.append(term("declare-const", name, sort))
        return name

    def positive_real(name):
        variable(name, "Real")
        require(term(">",name,"0"))
        return name

    x, scaled, g = {}, {}, {}
    for j in range(6):
        present = [s for s in nodes if (carrier if s == BAR else s) >> j & 1]
        for s in nodes:
            x[j,s] = positive_real(f"x{j}_{s}") if s in present else "0"
        for i,row in enumerate(rows):
            if row[j] == "0":
                continue
            for s in nodes:
                scaled[i,j,s] = x[j,s] if i == j or s not in present else positive_real(f"u{i}_{j}_{s}")
            if i != j:
                for s,t in combinations(present,2):
                    for op in ("<",">"):
                        require(term("=", term(op,x[j,s],x[j,t]), term(op,scaled[i,j,s],scaled[i,j,t])))

    for i,row in enumerate(rows):
        intrinsic = variable(f"r{i}","Real")
        for s in nodes:
            # Divide every row by its positive self-limitation. Each off-diagonal
            # scaled value represents the absolute normalized entry times x_j.
            summands = [scaled[i,j,s] if sign == "+" else term("-",scaled[i,j,s])
                        for j,sign in enumerate(row) if sign != "0"]
            g[i,s] = f"g{i}_{s}"
            lines.append(term("define-fun",g[i,s],"()","Real",term("+",intrinsic,*summands)))
            if s == BAR:
                require(term("<=",g[i,s],"0"))
            elif s >> i & 1:
                require(term("=",g[i,s],"0"))
            elif high[i] >> s & 1:
                require(term(">",g[i,s],"0"))
            elif low[i] >> s & 1:
                require(term("<=",g[i,s],"0"))
        if feasibility_only:
            continue
        for values in (x,g):
            require(term("=",any_of(term("<",values[i,BAR],values[i,s]) for s in vertices),
                              any_of(term(">",values[i,BAR],values[i,s]) for s in vertices)))

    if feasibility_only:
        return "\n".join([*lines,"(check-sat)",""])

    if projections:
        # These normalized affine observations share the same unknown weights.
        # Strict mean bounds therefore also hold for every signed sum below.
        def require_bounds(values):
            require(term("=",any_of(term("<",values[BAR],values[s]) for s in vertices),
                             any_of(term(">",values[BAR],values[s]) for s in vertices)))

        for i,row in enumerate(rows):
            columns = [j for j in range(6) if row[j] != "0"]
            for size in range(2,len(columns)+1):
                for selected in combinations(columns,size):
                    # Reversing every sign gives an identical mean-bound test.
                    for tail in product((1,-1),repeat=size-1):
                        signed = list(zip(selected,(1,*tail)))
                        require_bounds({s:term("+",*[scaled[i,j,s] if k == 1 else term("-",scaled[i,j,s])
                                                     for j,k in signed]) for s in (*vertices,BAR)})
        for i,j in combinations(range(6),2):
            for op in ("+","-"):
                require_bounds({s:term(op,x[i,s],x[j,s]) for s in (*vertices,BAR)})

    if log_scales:
        from ordered_log_scales import add_log_scales
        add_log_scales(rows,nodes,vertices,BAR,x,scaled,term,lines)

    varying = [any_of(term("distinct",x[i,s],x[i,vertices[0]]) for s in vertices[1:]) for i in range(6)]
    covariance = {}
    for i in range(6):
        for j in range(i):
            if rows[i][j] == rows[j][i] == "0":
                continue
            pos,neg = (variable(f"c{i}_{j}_{u}","Bool") for u in ("pos","neg"))
            covariance[i,j] = covariance[j,i] = {"+":pos,"-":neg}
            require(term("not",term("and",pos,neg)))
            for sign, dest in (("+",pos),("-",neg)):
                for pairs in (list(combinations(vertices,2)),[(s,BAR) for s in vertices]):
                    comparisons = []
                    for s,t in pairs:
                        for op,rev in ((">","<"),("<",">")):
                            comparisons.append(term("and",term(op,x[i,s],x[i,t]),
                                                   term(op if sign == "+" else rev,x[j,s],x[j,t])))
                    require(term("=>",dest,any_of(comparisons)))
    for i,row in enumerate(rows):
        require(term("=>",varying[i],any_of(term("and",varying[j],covariance[i,j][sign])
                                           for j,sign in enumerate(row) if i != j and sign != "0")))
    return "\n".join([*lines,"(check-sat)",""])
