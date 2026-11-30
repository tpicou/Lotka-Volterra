"""Shared column sums and principal-coordinate charts for a priced optimal mixture."""
from functools import lru_cache, reduce
from itertools import combinations
from operator import or_

from comparison_growth import basis_signs, parity
from optimal_mixtures import optimal_query
from ordered_mixtures import term


def sum_terms(entries):
    if len(entries) > 1:
        return term("+",*entries)
    return entries[0] if entries else "0"


def signed(value, sign):
    return value if sign == "+" else term("-",value)


def signed_order(lines, left, right, image_left, image_right, positive, negative):
    """The image values use one common real multiplier of the source values."""
    for op,reverse in (("<",">"),(">","<")):
        source = term("or",term("and",positive,term(op,left,right)),
                      term("and",negative,term(reverse,left,right)))
        lines.append(term("assert",term("=",term(op,image_left,image_right),source)))


def column_constraints(rows, nodes, carrier, lines):
    for j in range(6):
        receivers = [i for i,row in enumerate(rows) if row[j] != "0"]
        present = [s for s in nodes if (carrier if s == 64 else s) >> j & 1]
        for size in range(2,len(receivers)+1):
            for group in combinations(receivers,size):
                tag = "_".join(str(i) for i in group)
                values = {}
                for s in present:
                    name = f"column{j}_{tag}_{s}"
                    entries = [signed(f"x{j}_{s}" if i == j else f"u{i}_{j}_{s}",rows[i][j])
                               for i in group]
                    lines.append(term("define-fun",name,"()","Real",sum_terms(entries)))
                    values[s] = name
                # The full equilibrium is strictly positive. Its column sum
                # determines the sign of the common multiplier at every node.
                reference = values[63]
                for s in present:
                    if s != 63:
                        for op in ("<",">"):
                            lines.append(term("assert",term("=",term(op,values[s],"0"),
                                                            term(op,reference,"0"))))
                for s,t in combinations(present,2):
                    signed_order(lines,f"x{j}_{s}",f"x{j}_{t}",values[s],values[t],
                                 term(">",reference,"0"),term("<",reference,"0"))


@lru_cache(maxsize=256)
def pivot_signs(pattern, basis):
    matrix = [[{"+":1,"-":-1,"0":0}[sign] for sign in row] for row in pattern.split("/")]
    source = tuple(6+j if basis >> j & 1 else j for j in range(6))

    def ordered_minor(rows):
        return {parity(rows)*s for s in basis_signs(matrix,tuple(sorted(rows)))}

    denominator = ordered_minor(source)
    if len(denominator) != 1 or 0 in denominator:
        raise ValueError("The principal chart must have a fixed nonzero determinant")
    denominator_sign = next(iter(denominator))
    result = {}
    for i in range(6):
        target = i if basis >> i & 1 else 6+i
        for j in range(6):
            numerator = ordered_minor(source[:j]+(target,)+source[j+1:])
            result[i,j] = {denominator_sign*s for s in numerator}
    return result


def pivot_constraints(pattern, nodes, carrier, bases, lines):
    def displacement(i,s):
        if s == 63:
            return "0"
        baseline = f"x{i}_63"
        return term("-",f"x{i}_{s}",baseline) if (carrier if s == 64 else s) >> i & 1 else term("-",baseline)

    def growth(i,s):
        return "0" if s != 64 and s >> i & 1 else f"g{i}_{s}"

    for basis in bases:
        signs = pivot_signs(pattern,basis)
        totals = {(i,s):[] for i in range(6) for s in nodes}
        for i in range(6):
            for j in range(6):
                possible = signs[i,j]
                if possible == {0}:
                    continue
                multiplier = None
                if len(possible) > 1:
                    multiplier = f"pivotSign{basis}_{i}_{j}"
                    lines.append(term("declare-const",multiplier,"Real"))
                source = growth if basis >> j & 1 else displacement
                image = {"0":"0"}
                for s in nodes:
                    value = source(j,s)
                    if value not in image:
                        name = f"pivotImage{basis}_{i}_{j}_{s}"
                        lines.append(term("declare-const",name,"Real"))
                        image[value] = name
                    if image[value] != "0":
                        totals[i,s].append(image[value])
                for (v,a),(w,b) in combinations(image.items(),2):
                    if multiplier is not None:
                        signed_order(lines,v,w,a,b,term(">",multiplier,"0"),term("<",multiplier,"0"))
                    else:
                        for op,reverse in (("<",">"),(">","<")):
                            direction = op if possible == {1} else reverse
                            lines.append(term("assert",term("=",term(op,a,b),term(direction,v,w))))
        for (i,s),expressions in totals.items():
            target = (displacement if basis >> i & 1 else growth)(i,s)
            if target != "0" or expressions:
                lines.append(term("assert",term("=",target,sum_terms(expressions))))


def chart_query(pattern, active, record, principal=False):
    """All displayed changes of basis refer to the same sampled states and coefficients."""
    query = optimal_query(pattern,active,record)
    prefix,separator,suffix = query.partition("(check-sat)")
    if not separator or suffix.strip():
        raise ValueError("Expected a single final satisfiability check")
    scope = record[0]
    rooted = {s for s in range(1,63) if scope >> s & 1}
    nodes = sorted(set(active) | rooted | {0,63,64})
    carrier = reduce(or_,active)
    lines = []
    column_constraints(pattern.split("/"),nodes,carrier,lines)
    if principal:
        pivot_constraints(pattern,nodes,carrier,sorted(set(active)|rooted|{63}),lines)
    return prefix + "\n".join([*lines,"(check-sat)",""])
