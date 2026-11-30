"""Simultaneous size-biased certificates for all active subsets of a rooted component."""
from itertools import combinations, product

from ordered_mixtures import any_of, term


def joint_size_biased_query(pattern, vertices, root, excluded=(), residents=0, *, free_diagonal=False):
    """Construct one necessary linear formula with Boolean support selectors.

    Each selected support must be feasible. The rooted cycle also requires
    feasibility at all its supports, even if their mixture weight is zero.
    With free_diagonal=True each row may also have an independently scaled
    diagonal input. This permits an exposing price and unit population means.
    At other unselected supports the input can be any point in the named face.
    """
    rows = pattern.split("/")
    scope, high, low = root
    physical = sorted(set(vertices) | {s for s in range(1,63) if scope >> s & 1} | {0,63})
    mean_node = 64
    biased_node = tuple(range(65,71))
    nodes = (*physical,mean_node,*biased_node)
    lines = ["(set-logic QF_LRA)"]

    def impose(expression):
        lines.append(term("assert",expression))

    def equal(left, right):
        impose(term("=",left,right))

    def require_when(condition, expression):
        impose(term("=>",condition,expression))

    def variable(name, sort="Real"):
        lines.append(term("declare-const",name,sort))
        return name

    def define(name, sort, expression):
        lines.append(term("define-fun",name,"()",sort,expression))
        return name

    selected = {s:variable(f"active{s}","Bool") for s in vertices}
    impose(any_of(selected.values()))
    for active in excluded:
        # Remove exactly this previously excluded support stratum.
        impose(any_of(term("not",selected[s]) if s in active else selected[s] for s in vertices))
    members = {i:tuple(s for s in vertices if s >> i & 1) for i in range(6)}
    occupied = {i:define(f"occupied{i}","Bool",any_of(selected[s] for s in members[i])) for i in range(6)}

    def bounds(carrier, values, mean):
        return term("=",any_of(term("and",selected[s],term(">",values[s],mean)) for s in carrier),
                    any_of(term("and",selected[s],term("<",values[s],mean)) for s in carrier))

    second = {}
    for i in range(6):
        for j in range(i,6):
            together = any_of(selected[s] for s in members[i] if s >> j & 1)
            value = variable(f"second{i}_{j}")
            impose(term(">=",value,"0"))
            equal(term(">",value,"0"),together)
            second[i,j] = second[j,i] = value

    abundance = {}
    for i in range(6):
        abundance[i] = {s:variable(f"x{i}_{s}") if s >> i & 1 else "0" for s in physical}
        for s in physical:
            if s >> i & 1:
                impose(term(">",abundance[i][s],"0"))
        abundance[i][mean_node] = define(f"mean{i}","Real",term("ite",occupied[i],"1","0"))
        abundance[i].update({biased_node[j]:second[i,j] for j in range(6)})

    scaled = {}
    for j in range(6):
        for h,row in enumerate(rows):
            if row[j] == "0":
                continue
            previous = []
            for s in nodes:
                x = abundance[j][s]
                value = x
                if (free_diagonal or j != h) and x != "0":
                    value = variable(f"input{h}_{j}_{s}")
                    impose(term(">=",value,"0"))
                    equal(term(">",value,"0"),term(">",x,"0"))
                    for other, scaled_other in previous:
                        for op in ("<",">"):
                            equal(term(op,x,other),term(op,value,scaled_other))
                    previous.append((x,value))
                scaled[h,j,s] = value

    for h,row in enumerate(rows):
        intrinsic = variable(f"r{h}")
        growth = {}
        for s in nodes:
            summands = [scaled[h,j,s] if sign == "+" else term("-",scaled[h,j,s])
                        for j,sign in enumerate(row) if sign != "0"]
            growth[s] = define(f"g{h}_{s}","Real",term("+",intrinsic,*summands))
        impose(term("=" if residents >> h & 1 else "<=",growth[mean_node],"0"))
        require_when(occupied[h],term("=",growth[biased_node[h]],"0"))
        for s in physical:
            if s >> h & 1:
                sign = "="
            elif high[h] >> s & 1:
                sign = ">"
            elif low[h] >> s & 1:
                sign = "<="
            else:
                continue
            condition = term(sign,growth[s],"0")
            if s in (0,63) or scope >> s & 1:
                impose(condition)
            else:
                require_when(selected[s],condition)
        for values in (abundance[h],growth):
            impose(bounds(vertices,values,values[mean_node]))
            for i in range(6):
                require_when(occupied[i],bounds(members[i],values,values[biased_node[i]]))

    for i in range(6):
        require_when(occupied[i],term(">=",second[i,i],"1"))
        varying = any_of(term("and",selected[s],term("distinct",abundance[i][s],"1")) for s in vertices)
        require_when(occupied[i],term("=",term(">",second[i,i],"1"),varying))
    for size in (2,3):
        for group in combinations(range(6),size):
            condition = term("and",*(occupied[i] for i in group))
            for tail in product((-1,1),repeat=size-1):
                signs = (1,*tail)
                terms = [second[i,j] if signs[k] == signs[l] else term("-",second[i,j])
                         for k,i in enumerate(group) for l,j in enumerate(group)]
                require_when(condition,term(">=",term("+",*terms),str(sum(signs)**2)))
    return "\n".join([*lines,"(check-sat)",""])
