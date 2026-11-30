"""Reparametrize the growth vector around every feasible support on a proposed cycle."""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import gcd

from invasion_query import polynomials, setup
from itinerary_query import possible_itineraries
from itinerary_sign_cuts import AnchorCuts


def pivot_query(pattern, degree=0, subpatterns=False, weight_test=None, prune=False, shared_driver=None,
                restrict_all_faces=False, row_dominance=False, exclude_paths=()):
    if restrict_all_faces and shared_driver is None:
        raise ValueError("Restriction of the boundary domain requires a shared driver.")
    if weight_test not in (None, "global", "cyclic", "proper"):
        raise ValueError("Unknown itinerary weight test.")
    entries, ng = setup(pattern, subpatterns)
    n = len(entries)
    comparisons = []
    if row_dominance:
        if subpatterns:
            raise ValueError("Conditional row comparisons require an exact pattern.")
        def factor(mask):
            return (mask.bit_length()-1,) if mask else ()
        def scales(i,j):
            choices = {((),())}
            for k in range(n):
                ai,gi = entries[i][k]
                aj,gj = entries[j][k]
                if ai and ai == aj:
                    choices.add((factor(gj),factor(gi)))
            return choices

        for i in range(n):
            other = tuple(j for j in range(n) if j != i)
            groups = [(j,) for j in other]
            if row_dominance >= 2:
                groups.extend(combinations(other,2))
            for js in groups:
                weights = set()
                for ratios in product(*(scales(i,j) for j in js)):
                    wi = tuple(sorted(g for left,_ in ratios for g in left))
                    ws = tuple(tuple(sorted(right + tuple(g for k,(left,_) in enumerate(ratios)
                                                          if h != k for g in left)))
                               for h,(_,right) in enumerate(ratios))
                    weights.add((wi,ws))
                for wi,ws in sorted(weights):
                    guards = []
                    for k in range(n):
                        if k == i:
                            continue
                        ai,gi = entries[i][k]
                        # Entries are those of -A. Sum equal monomials before checking a sign.
                        left = tuple(sorted(wi+factor(gi)))
                        delta = {left:-ai}
                        for j,wj in zip(js,ws):
                            aj,gj = entries[j][k]
                            right = tuple(sorted(wj+factor(gj)))
                            delta[right] = delta.get(right,0)+aj
                        delta = tuple(sorted((m,v) for m,v in delta.items() if v))
                        if any(v<0 for _,v in delta):
                            if not any(v>0 for _,v in delta):
                                break
                            guards.append(delta)
                    else:
                        comparisons.append((i,js,wi,ws,tuple(guards)))
    if shared_driver is not None:
        a, b = shared_driver
        if subpatterns or a == b or min(a,b) < 0 or max(a,b) >= n:
            raise ValueError("The shared-driver test requires two distinct species in an exact pattern.")
        predecessors = [{k for k in range(n) if k != i and entries[i][k][0]} for i in (a,b)]
        if len(predecessors[0]) != 1 or predecessors[0] != predecessors[1]:
            raise ValueError("The two species must have the same single external driver.")
        driver = next(iter(predecessors[0]))
        if entries[a][driver][0] != entries[b][driver][0]:
            raise ValueError("The responses to the shared driver must have the same sign.")
    full = (1 << n) - 1
    outer = polynomials(entries)
    intrinsic = polynomials(entries, True)
    cuts = AnchorCuts(pattern, subpatterns) if prune else None
    possible = possible_itineraries(pattern.split("/"), cuts=cuts)
    if exclude_paths:
        excluded = {tuple(path) for path in exclude_paths}
        if not excluded.issubset(set(possible)):
            raise ValueError("A listed itinerary is outside the finite candidate set.")
        possible = [path for path in possible if tuple(path) not in excluded]
    powers = [()]
    for d in range(1, degree + 1):
        powers.extend(combinations_with_replacement(range(ng), d))

    moments = {}
    forms = {}
    expressions = []

    @lru_cache(None)
    def moment(anchor, mask, k, multiplier):
        e = tuple(((mask >> j) & 1) + multiplier.count(j) for j in range(ng))
        name = "h" + "_".join(map(str, (anchor, *e, k)))
        moments[name] = (anchor, k, tuple(j for j, v in enumerate(e) if v))
        return name

    @lru_cache(None)
    def form(anchor, s, i):
        terms = {key: coeff for key, coeff in outer[s, i].items() if anchor >> key[1] & 1}
        terms.update({key: coeff for key, coeff in intrinsic[s, i].items() if not anchor >> key[1] & 1})
        divisor = 0
        common = 0 if subpatterns else (1 << ng) - 1
        for (m, _), c in terms.items():
            divisor = gcd(divisor, abs(c))
            common &= m
        return tuple(sorted((m ^ common, k, c // divisor) for (m, k), c in terms.items()))

    def render(anchor, f, multiplier):
        terms = []
        for mask, k, coeff in f:
            v = moment(anchor, mask, k, multiplier)
            if abs(coeff) != 1:
                v = f"(* {abs(coeff)} {v})"
            terms.append(v if coeff > 0 else f"(- {v})")
        return terms[0] if len(terms) == 1 else "(+ " + " ".join(terms) + ")"

    def requirement(anchor, f, sign):
        key = (anchor, f, sign)
        if key not in forms:
            label = f"b{len(forms)}"
            forms[key] = label
            op = ">" if sign else "<="
            parts = []
            for u in powers:
                value = f"({op} {render(anchor, f, u)} 0)"
                if subpatterns and u and sign:
                    on = " ".join(f"on{j}" for j in sorted(set(u)))
                    value = f"(=> (and {on}) {value})"
                parts.append(value)
            expressions.append(f"(define-fun {label} () Bool (and " + " ".join(parts) + "))")
        return forms[key]

    def known(f, positive, nonpositive):
        # Nonnegative contributions alone only give strict positivity if at
        # least one genuinely positive, nonvanishing contribution is present.
        directions = set()
        strict = set()
        for mask, k, c in f:
            if positive >> k & 1:
                direction = 1 if c > 0 else -1
                if not subpatterns or not mask:
                    strict.add(direction)
            elif nonpositive >> k & 1:
                direction = -1 if c > 0 else 1
            else:
                return None
            directions.add(direction)
        if directions == {1} and strict:
            return True
        if directions == {-1}:
            return False
        return None

    # A union can be simplified once entire conjunctions have been formed.
    branches = set()
    branch_supports = {}
    proper_branches = set()
    all_positive = {(full ^ (1 << i), i, True) for i in range(n)}
    for path in possible:
        needed_comparisons = [k for k,(i,js,wi,ws,guards) in enumerate(comparisons)
                              if any(not s & (1 << i) and all(s & (1 << j) for j in js) for s in path)]
        order = None
        if shared_driver is not None:
            union = 0
            for s in path:
                union |= s
            if union == full or restrict_all_faces:
                directions = [(i,j) for i,j in [(a,b),(b,a)]
                              if all(not s & (1 << j) or s & (1 << i) for s in path)]
                if not directions:
                    continue
                if len(directions) == 1:
                    order = directions[0]
        original = set(all_positive)
        for s, t in zip(path, path[1:] + path[:1]):
            for i in range(n):
                bit = 1 << i
                if s & bit:
                    original.add((s ^ bit, i, True))
                if (t & ~s) & bit:
                    original.add((s, i, True))
                if (s & ~t) & bit:
                    original.add((t, i, False))
        new = set()
        bad = False
        for anchor in (full, *path):
            pos, nonpos = anchor, 0
            for s, i, sign in original:
                if s == anchor and not anchor >> i & 1:
                    if sign:
                        pos |= 1 << i
                    else:
                        nonpos |= 1 << i
            if pos & nonpos:
                bad = True
                break
            for s, i, sign in sorted(original):
                f = form(anchor, s, i)
                certain = known(f, pos, nonpos)
                if certain is not None:
                    if certain != sign:
                        bad = True
                        break
                else:
                    new.add(requirement(anchor, f, sign))
            if bad:
                break
            for idx in needed_comparisons:
                label = f"dom{anchor}_{idx}"
                if label not in forms:
                    i,js,wi,ws,guards = comparisons[idx]
                    scale_coordinate = (anchor & -anchor).bit_length()-1
                    conditions = []
                    for delta in guards:
                        terms = []
                        for monomial,c in delta:
                            value = moment(anchor,0,scale_coordinate,monomial)
                            if abs(c) != 1:
                                value = f"(* {abs(c)} {value})"
                            terms.append(value if c>0 else f"(- {value})")
                        conditions.append("(>= (+ " + " ".join(terms) + ") 0)")
                    tests = []
                    for u in powers:
                        left = render(anchor, form(anchor,0,i), tuple(sorted(u+wi)))
                        rights = [render(anchor,form(anchor,0,j),tuple(sorted(u+wj))) for j,wj in zip(js,ws)]
                        right = rights[0] if len(rights) == 1 else "(+ " + " ".join(rights) + ")"
                        tests.append(f"(<= {left} {right})")
                    consequent = "(and " + " ".join(tests) + ")"
                    if conditions:
                        consequent = "(=> (and " + " ".join(conditions) + ") " + consequent + ")"
                    expressions.append(f"(define-fun {label} () Bool {consequent})")
                    forms[label] = label
                new.add(label)
            if order:
                i,j = order
                # eta_i >= eta_j iff |a_j| r_i >= |a_i| r_j. Positive row
                # scalings preserve this comparison, and coordinate changes
                # at the common driver multiply both offsets equally.
                extras = [((mask.bit_length()-1,) if mask else ())
                          for mask in (entries[j][driver][1],entries[i][driver][1])]
                for m,u in enumerate(powers):
                    label = f"order{anchor}_{i}_{j}_{m}"
                    if label not in forms:
                        lhs = render(anchor, form(anchor,0,i), tuple(sorted(u+extras[0])))
                        rhs = render(anchor, form(anchor,0,j), tuple(sorted(u+extras[1])))
                        expressions.append(f"(define-fun {label} () Bool (>= {lhs} {rhs}))")
                        forms[label] = label
                    new.add(label)
            # The variables of an exterior species are products of its rate
            # at the anchor with nonnegative gain monomials. Use the sign
            # forced by this specific candidate at every represented moment.
            for i in range(n):
                bit = 1 << i
                if anchor & bit:
                    continue
                if (pos | nonpos) & bit:
                    new.add(("sign", anchor, i, bool(pos & bit)))
        if not bad:
            branch = frozenset(new)
            branches.add(branch)
            if weight_test is not None:
                branch_supports.setdefault(branch, set()).update(path)
                union = 0
                for s in path:
                    union |= s
                if union != full:
                    proper_branches.add(branch)
    signed = {}
    if weight_test in ("global", "cyclic"):
        for s in range(full):
            for i in range(n):
                if not s & (1 << i):
                    signed[s, i] = render(full, form(full, s, i), ())
    queries = []
    moment_index = {}
    for name, (anchor, k, indices) in moments.items():
        moment_index.setdefault((anchor, k), []).append((name, indices))
    for clause in sorted(branches, key=lambda c: sorted(map(str, c))):
        parts = []
        for term in sorted(clause, key=str):
            if isinstance(term, str):
                parts.append(term)
                continue
            _, anchor, i, positive = term
            for name, indices in moment_index.get((anchor, i), []):
                op = ">" if positive else "<="
                sign = f"({op} {name} 0)"
                if positive and subpatterns and indices:
                    active = " ".join(f"on{j}" for j in indices)
                    sign = f"(=> (and {active}) {sign})"
                parts.append(sign)
        expr = "(and " + " ".join(parts) + ")" if parts else "true"
        if weight_test is None or weight_test != "proper" or clause in proper_branches:
            queries.append((clause, expr))
    out = ["(set-logic QF_LRA)"]
    if subpatterns:
        out += [f"(declare-const on{j} Bool)" for j in range(ng)]
    for name, (anchor, k, indices) in sorted(moments.items()):
        resident = bool(anchor >> k & 1)
        out.append(f"(declare-const {name} Real)")
        if subpatterns and indices:
            active = " ".join(f"on{j}" for j in indices)
            out.append(f"(assert (=> (not (and {active})) (= {name} 0)))")
            if resident:
                out.append(f"(assert (=> (and {active}) (> {name} 0)))")
        elif resident:
            out.append(f"(assert (> {name} 0))")
    out += expressions
    tags = []
    for j, (_, expr) in enumerate(queries):
        tags.append(f"cycle{j}")
        out.append(f"(define-fun cycle{j} () Bool {expr})")
    if weight_test in (None, "proper"):
        out.append("(assert (or " + " ".join(tags) + "))" if tags else "(assert false)")
    else:
        def disjunction(tests):
            return "(or " + " ".join(tests) + ")" if tests else "false"

        verts = range(full) if weight_test == "global" else sorted({s for members in branch_supports.values()
                                                                    for s in members})
        for s in verts:
            out.append(f"(declare-const hbad{s} Bool)")
        constraints = [disjunction(tags), disjunction([f"hbad{s}" for s in verts])]
        for s in verts:
            if weight_test == "cyclic":
                available = [tag for tag, (c, _) in zip(tags, queries) if s in branch_supports[c]]
                feasible = disjunction(available)
            else:
                conditions = [f"(> {signed[s ^ (1 << i), i]} 0)" for i in range(n) if s & (1 << i)]
                feasible = "(and " + " ".join(conditions) + ")" if conditions else "true"
            constraints.append(f"(=> hbad{s} {feasible})")
        for i in range(n):
            missing = [s for s in verts if not s & (1 << i)]
            positive = disjunction([f"(and hbad{s} (> {signed[s,i]} 0))" for s in missing])
            negative = disjunction([f"(and hbad{s} (< {signed[s,i]} 0))" for s in missing])
            constraints.append(f"(=> {positive} {negative})")
        badweights = "(and " + " ".join(constraints) + ")"
        if weight_test == "cyclic":
            badweights = disjunction([badweights] + [tag for tag,(c,_) in zip(tags,queries) if c in proper_branches])
        out.append(f"(assert {badweights})")
    return "\n".join([*out, "(check-sat)"]) + "\n"
