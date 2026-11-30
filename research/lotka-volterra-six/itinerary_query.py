"""Exclude invasion cycles by listing possible itineraries and lifting their inequalities."""
from functools import lru_cache
from itertools import combinations_with_replacement
from math import gcd

from invasion_query import polynomials, setup
from invasion_signs import masks
from itinerary_sign_cuts import AnchorCuts


def possible_itineraries(rows, limit=100000, cuts=None):
    """Enumerate every simple cycle left by the sign overgraph and its pairwise cuts."""
    n = len(rows)
    full, pos, neg, force = masks(rows)
    found = set()
    visited = 0
    for growers in range(1, full + 1):
        if full & ~(pos[full] | growers):
            continue
        feasible = [s for s in range(full + 1) if not s & ~(pos[s] | growers)]
        proper = [s for s in feasible if s not in (0, full)]
        certain = {0, full} | {1 << i for i in range(n) if growers >> i & 1}
        nonpositive = {s: full & ~(s | pos[s] | growers) for s in proper}
        positive = {s: force[s, full] | (growers & ~neg[s]) for s in proper}
        edges = {s: [] for s in proper}
        for s in proper:
            for t in proper:
                gain, loss = t & ~s, s & ~t
                if not gain or gain & nonpositive[s] or loss & positive[t]:
                    continue
                suppressed = loss | nonpositive[t]
                incompatible = {u for u in feasible if u != t and not t & ~u
                                and (not (u ^ t) & ~suppressed or force[t, u] & suppressed)}
                if not incompatible & (certain | {s, t}):
                    edges[s].append((t, sum(1 << u for u in incompatible)))

        # Any two vertices on a directed cycle are mutually reachable.
        reach = {s: {s} | {t for t, _ in ways} for s, ways in edges.items()}
        for k in proper:
            for s in proper:
                if k in reach[s]:
                    reach[s] |= reach[k]
        edges = {s: [(t, h) for t, h in ways if s in reach[t]] for s, ways in edges.items()}

        def visit(path, used, blocked, required_pos, required_nonpos, forced_pos, forced_nonpos):
            nonlocal visited
            visited += 1
            if visited > 5000000:
                raise ValueError("Itinerary enumeration exceeded its path work limit.")
            s, start = path[-1], path[0]
            previous = path[-2] if len(path) > 1 else 0
            for t, extra in edges[s]:
                bit = 1 << t
                if previous & t & ~s or t < start or blocked & bit or extra & (used | bit):
                    continue
                rp, rn, fp, fn = required_pos, required_nonpos, forced_pos, forced_nonpos
                if cuts is not None:
                    ep, en = cuts.edge(s, t)
                    ap, an = cuts.forced(s, s | t, previous & ~s)
                    rp, rn, fp, fn = rp | ep, rn | en, fp | ap, fn | an
                    if (rp & (rn | fn)) or (rn & fp):
                        continue
                if t == start:
                    if len(path) >= 3 and not s & path[1] & ~start:
                        if cuts is not None:
                            ap, an = cuts.forced(start, start | path[1], s & ~start)
                            if (rp & an) or (rn & ap):
                                continue
                        found.add(tuple(path))
                        if len(found) > limit:
                            raise ValueError("Itinerary enumeration exceeded its work limit.")
                elif not used & bit:
                    visit(path + [t], used | bit, blocked | extra, rp, rn, fp, fn)

        for s in proper:
            if cuts is None:
                visit([s], 1 << s, 0, 0, 0, 0, 0)
            else:
                fp, fn = cuts.forced(full, full, 0)
                visit([s], 1 << s, 0, cuts.residents(full), 0, fp, fn)
    return sorted(found)


def itinerary_query(pattern, degree=1, subpatterns=False, fixed_tree=False, prune=False):
    """Existence of a lifted solution to at least one complete cycle's requirements."""
    rows = pattern.split("/")
    if fixed_tree and not subpatterns:
        raise ValueError("An explicitly fixed tree is only needed for optional gains.")
    entries, ng = setup(pattern, subpatterns and not fixed_tree)
    n = len(rows)
    polynomials_by_face = polynomials(entries)
    forms = []
    by_form = {}

    @lru_cache(maxsize=None)
    def literal(s, i, positive):
        poly = polynomials_by_face[s, i]
        strict_term = not subpatterns or any(m == 0 for m, _ in poly)
        if strict_term and all(c > 0 for c in poly.values()):
            return None if positive else 0
        if strict_term and all(c < 0 for c in poly.values()):
            return 0 if positive else None
        # Remove common strictly positive factors without changing a sign.
        divisor = 0
        common = 0 if subpatterns else (1 << ng) - 1
        for (m, _), c in poly.items():
            divisor = gcd(divisor, abs(c))
            common &= m
        f = tuple(sorted((m ^ common, k, c // divisor) for (m, k), c in poly.items()))
        if f not in by_form:
            forms.append(f)
            by_form[f] = len(forms)
        return by_form[f] if positive else -by_form[f]

    clauses = set()
    cuts = AnchorCuts(pattern, subpatterns) if prune else None
    for path in possible_itineraries(rows, cuts=cuts):
        required = set()
        for s, t in zip(path, path[1:] + path[:1]):
            for i in range(n):
                bit = 1 << i
                if s & bit:
                    required.add(literal(s ^ bit, i, True))
                if (t & ~s) & bit:
                    required.add(literal(s, i, True))
                elif (s & ~t) & bit:
                    required.add(literal(t, i, False))
        required.discard(None)
        if 0 not in required and not any(-i in required for i in required):
            clauses.add(frozenset(required))
    minimal = []
    for clause in sorted(clauses, key=lambda c: (len(c), sorted(c))):
        if not any(c <= clause for c in minimal):
            minimal.append(clause)

    moments = {}
    multipliers = [()]
    for d in range(1, degree + 1):
        multipliers.extend(combinations_with_replacement(range(ng), d))

    @lru_cache(maxsize=None)
    def variable(mask, k, multiplier):
        powers = tuple(((mask >> j) & 1) + multiplier.count(j) for j in range(ng))
        name = "h" + "_".join(map(str, (*powers, k)))
        moments[name] = tuple(j for j, power in enumerate(powers) if power)
        return name

    def multiple(form, multiplier):
        terms = []
        for m, k, c in form:
            term = variable(m, k, multiplier)
            if abs(c) != 1:
                term = f"(* {abs(c)} {term})"
            terms.append(term if c > 0 else f"(- {term})")
        return "(+ " + " ".join(terms) + ")"

    def ref(i):
        return f"pos{i}" if i > 0 else f"nonpos{-i}"

    definitions = []
    for i in sorted({i for clause in minimal for i in clause}):
        relation = ">" if i > 0 else "<="
        tests = []
        for u in multipliers:
            active = " ".join(f"on{j}" for j in sorted(set(u)))
            inequality = f"({relation} {multiple(forms[abs(i)-1], u)} 0)"
            if subpatterns and u and i > 0:
                inequality = f"(=> (and {active}) {inequality})"
            tests.append(inequality)
        definitions.append(f"(define-fun {ref(i)} () Bool (and " + " ".join(tests) + "))")
    branches = ["(and " + " ".join(ref(i) for i in sorted(c)) + ")" if c else "true"
                for c in minimal]
    query = ["(set-logic QF_LRA)"]
    if subpatterns:
        query.extend(f"(declare-const on{j} Bool)" for j in range(ng))
    for v, indices in sorted(moments.items()):
        query.append(f"(declare-const {v} Real)")
        if subpatterns and indices:
            active = " ".join(f"on{j}" for j in indices)
            query.extend([f"(assert (>= {v} 0))", f"(assert (= (> {v} 0) (and {active})))"])
        else:
            query.append(f"(assert (> {v} 0))")
    query.extend(definitions)
    query.append("(assert (or " + " ".join(branches) + "))" if branches else "(assert false)")
    query.append("(check-sat)")
    return "\n".join(query) + "\n"
