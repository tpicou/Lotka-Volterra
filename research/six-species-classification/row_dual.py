"""Linear relaxation of support exclusion by a nonnegative combination of resident rows."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
import re

from invasion_query import polynomials, setup


def parse_scope_field(field):
    if field == "LIMIT":
        raise ValueError("The cycle enumeration did not finish.")
    records = []
    for item in filter(None, field.split(",")):
        scope, high, low = item.split(":")
        high = tuple(int(v, 16) for v in high.split("+"))
        low = tuple(int(v, 16) for v in low.split("+"))
        if len(high) != 6 or len(low) != 6 or any(x & y for x,y in zip(high,low)):
            raise ValueError("Malformed cycle signs.")
        records.append((int(scope,16), high, low))
    return records


def minor_expansion(entries):
    @lru_cache(None)
    def determinant(rows, columns):
        if not rows:
            return {0: 1}
        if len(set(rows)) != len(rows) or len(set(columns)) != len(columns):
            return {}
        coefficients = defaultdict(int)
        for k, j in enumerate(columns):
            sign, mask = entries[rows[0]][j]
            if sign:
                minor = determinant(rows[1:], columns[:k] + columns[k+1:])
                for monomial, value in minor.items():
                    coefficients[mask | monomial] += sign * (-1)**k * value
        return {m: v for m,v in coefficients.items() if v}
    return determinant


def candidate_anchors(record):
    scope, high, _ = record
    n = len(high)
    full = (1 << n) - 1
    others = []
    for support in range(1,full):
        if all(high[i] >> (support ^ (1 << i)) & 1 for i in range(n) if support >> i & 1):
            others.append(support)
    others.sort(key=lambda s:(not bool(scope >> s & 1), -s.bit_count(), s))
    return [full, *others, *([0] if any(bits & 1 for bits in high) else [])]


def dual_query(pattern, records, anchor=None, groups=False, bounded_residents=0, shared=None):
    entries, _ = setup(pattern)
    n = len(entries)
    full = (1 << n) - 1
    outer = polynomials(entries)
    intrinsic = polynomials(entries, True)
    determinant = minor_expansion(entries)
    anchor = full if anchor is None else anchor
    if anchor != full and (len(records) != 1 or anchor not in candidate_anchors(records[0])):
        raise ValueError("A boundary anchor must be feasible under the proposed cycle signs.")
    role = []
    for k in range(n):
        if anchor >> k & 1 or (anchor != full and records[0][1][k] >> anchor & 1):
            role.append(1)
        elif anchor != full and records[0][2][k] >> anchor & 1:
            role.append(-1)
        else:
            role.append(0)
    reference = (anchor & -anchor).bit_length()-1 if anchor else role.index(1)

    def conjunction(items):
        items = set(items)
        if "false" in items:
            return "false"
        items.discard("true")
        return "(and " + " ".join(sorted(items)) + ")" if items else "true"

    declarations = ["(set-logic QF_LRA)"]
    definitions = []
    variables = set()
    literals = {}

    def expression(poly):
        items = tuple(sorted((key,v) for key,v in poly.items() if v))
        terms = []
        for (m,k), c in items:
            variable = f"v{m}_{k}"
            if variable not in variables:
                variables.add(variable)
                declarations.append(f"(declare-const {variable} Real)")
                if role[k]:
                    op = ">" if role[k] > 0 else "<="
                    declarations.append(f"(assert ({op} {variable} 0))")
            term = variable if abs(c) == 1 else f"(* {abs(c)} {variable})"
            terms.append(term if c > 0 else f"(- {term})")
        return "0" if not terms else terms[0] if len(terms)==1 else "(+ "+" ".join(terms)+")"

    def literal(poly, strict):
        items = tuple(sorted((key,v) for key,v in poly.items() if v))
        if not items:
            return "false" if strict else "true"
        if all(role[k] > 0 for (_,k),_ in items):
            if all(c > 0 for _,c in items):
                return "true" if strict else "false"
            if all(c < 0 for _,c in items):
                return "false" if strict else "true"
        key = items, strict
        if key not in literals:
            expr = expression(poly)
            label = f"q{len(literals)}"
            definitions.append(f"(define-fun {label} () Bool ({'>' if strict else '<='} {expr} 0))")
            literals[key] = label
        return literals[key]

    def sign_test(poly, sign, strict=False):
        # Test sign * poly >= 0 (or > 0) by multiplying by a positive resident source.
        factor = sign if strict else -sign
        value=literal({(m,reference): factor*c for m,c in poly.items()}, strict)
        if shared is not None:
            shared["sgn",tuple(sorted((m,factor*c) for m,c in poly.items())),strict]=value
        return value

    supports = {s for cycle,_,_ in records for s in range(1, full) if cycle >> s & 1}
    if any(bounded_residents & ~s for s in supports):
        raise ValueError("A bounded resident must be common to the whole support family.")
    outsider_sets = defaultdict(set)
    for cycle,_,low in records:
        for s in supports:
            if not cycle >> s & 1:
                continue
            absent = full ^ s
            if groups:
                eligible = absent & ~sum(1<<i for i in range(n) if low[i]>>s & 1)
                block = eligible
                while block:
                    outsider_sets[s].add(block)
                    block = (block-1) & eligible
            for i in range(n):
                if absent >> i & 1:
                    outsider_sets[s].add(1<<i)
    options = defaultdict(set)
    comparisons = {}
    for i in range(n):
        others = [j for j in range(n) if j != i]
        for size in range(n):
            for residents in combinations(others, size):
                mask = sum(1 << j for j in residents)
                applies = [s for s in supports if not mask & ~s and not s >> i & 1]
                if not applies:
                    continue
                blocks = {b for s in applies for b in outsider_sets[s] if b >> i & 1}
                for columns in combinations(others, size):
                    den = determinant(residents, columns)
                    if not den:
                        continue
                    numerators = [determinant(residents[:t]+(i,)+residents[t+1:], columns)
                                  for t in range(size)]
                    residual = [determinant(residents+(i,), columns+(k,)) for k in range(n)]
                    for sign in (1, -1):
                        guards = [sign_test(den,sign,True)]
                        guards.extend(sign_test(d,sign) for j,d in zip(residents,numerators)
                                      if not bounded_residents >> j & 1)
                        if "false" in guards:
                            continue
                        positive_residual = sum(1<<k for k in range(n)
                                                if any(sign*c>0 for c in residual[k].values()))
                        outside = [sign_test(residual[k],-sign) for k in range(n)]
                        valid = {}
                        for block in blocks:
                            if block & positive_residual:
                                remaining = [outside[k] for k in range(n) if not block >> k & 1]
                                if "false" not in remaining:
                                    valid[block] = remaining
                        if not valid:
                            continue
                        offset = defaultdict(int)
                        for k in range(n):
                            if anchor >> k & 1:
                                for m,c in residual[k].items():
                                    offset[m,k] += sign*c
                        if not anchor >> i & 1:
                            for m,c in den.items():
                                offset[m,i] += sign*c
                        for j, d in zip(residents,numerators):
                            if not anchor >> j & 1:
                                for m,c in d.items():
                                    offset[m,j] -= sign*c
                        if shared is not None:
                            shared["delta",i,residents,columns,sign]=expression(offset)
                        guards.append(literal(offset, True))
                        if "false" in guards:
                            continue
                        for block,remaining in valid.items():
                            condition = conjunction([*guards,*remaining])
                            if condition not in comparisons:
                                label = f"w{len(comparisons)}"
                                definitions.append(f"(define-fun {label} () Bool {condition})")
                                comparisons[condition] = label
                            for s in applies:
                                if block in outsider_sets[s]:
                                    options[s,block,i].add(comparisons[condition])

    forbidden = defaultdict(set)
    for s in supports:
        for block in outsider_sets[s]:
            lists = [options[s,block,i] for i in range(n) if block >> i & 1]
            if all(lists):
                forbidden[s].add(conjunction("(or "+" ".join(sorted(values))+")" for values in lists))

    branches = set()
    for cycle, high, low in records:
        tests = []
        for i in range(n):
            for s in range(full):
                if s >> i & 1 or not (high[i] | low[i]) >> s & 1:
                    continue
                form = {key: c for key,c in outer[s,i].items() if anchor >> key[1] & 1}
                form.update({key: c for key,c in intrinsic[s,i].items() if not anchor >> key[1] & 1})
                if shared is not None:
                    shared["rate",s,i]=expression(form)
                tests.append(literal(form, bool(high[i] >> s & 1)))
        wedges = {label for s in supports if cycle >> s & 1 for label in forbidden[s]}
        tests.extend(f"(not {label})" for label in wedges)
        branches.add(conjunction(tests))
    alternatives = "(or " + " ".join(sorted(branches)) + ")" if branches else "false"
    return "\n".join([*declarations, *definitions, f"(assert {alternatives})", "(check-sat)", ""])


def joint_dual_query(pattern, record, anchors, groups=False, bounded_residents=0):
    """Enforce equal raw bordered numerators across different feasible bases."""
    commands = ["(set-logic QF_LRA)"]
    first = {}
    for i, a in enumerate(anchors):
        quantities = {}
        query = dual_query(pattern,[record],a,groups,bounded_residents,quantities)
        def rename(text):
            return re.sub(r"\b(?:v\d+_\d+|q\d+|w\d+)\b", lambda m: f"b{i}_{m[0]}", text)
        commands.extend(rename(line) for line in query.splitlines()[1:-1])
        for key,expr in quantities.items():
            value = rename(expr)
            if key in first:
                if value != first[key]:
                    commands.append(f"(assert (= {first[key]} {value}))")
            else:
                first[key] = value
    commands.append("(check-sat)")
    return "\n".join(commands)+"\n"
