"""Generate an exact SMT-LIB weak-invasion-cycle query for an admissible SCC.

An edge goes from column to row. Strictly positive row and coordinate scalings
preserve all support feasibility and invasion signs. Set magnitudes on an
undirected spanning tree to one; make each other nonzero magnitude a positive
real variable. The last positive equilibrium coordinate is one by homogeneity.
"""
import argparse
from functools import lru_cache
from itertools import permutations


def setup(pattern, include_subpatterns=False):
    rows = pattern.split("/")
    n = len(rows)
    if not 2 <= n <= 6 or any(len(r) != n for r in rows):
        raise ValueError("The pattern must be a square matrix of size 2 through 6.")
    if any(s not in "-+0" for r in rows for s in r) or any(rows[i][i] != "-" for i in range(n)):
        raise ValueError("Invalid sign matrix or nonnegative diagonal.")
    reach = [set([i]) | {j for j in range(n) if rows[j][i] != "0"} for i in range(n)]
    for k in range(n):
        for i in range(n):
            if k in reach[i]:
                reach[i].update(reach[k])
    if any(len(r) != n for r in reach):
        raise ValueError("A single strong component is required.")
    for length in range(2, n + 1):
        for p in permutations(range(n), length):
            if p[0] != min(p):
                continue
            edges = [rows[j][i] for i, j in zip(p, p[1:] + p[:1])]
            if "0" not in edges and edges.count("-") != 1:
                raise ValueError("Every directed cycle must have one negative edge.")
    # Each nonzero entry of -A is (coefficient, bit mask of gain factors).
    components = list(range(n))
    gains = 0
    entries = []
    for i, row in enumerate(rows):
        result = []
        for j, sign in enumerate(row):
            factor = 0
            if i != j and sign != "0":
                a, b = components[i], components[j]
                if a != b and not include_subpatterns:
                    components = [a if c == b else c for c in components]
                else:
                    factor = 1 << gains
                    gains += 1
            result.append(({"-": 1, "+": -1, "0": 0}[sign], factor))
        entries.append(result)
    return entries, gains


def polynomials(entries, intrinsic=False):
    """Return every missing-species growth numerator as sum x*_k times minors."""
    n = len(entries)

    @lru_cache(maxsize=None)
    def det(rows, cols):
        if not rows:
            return {0: 1}
        result = {}
        for p, j in enumerate(cols):
            sign, factor = entries[rows[0]][j]
            if not sign:
                continue
            rest = det(rows[1:], cols[:p] + cols[p+1:])
            for mask, coeff in rest.items():
                term = mask | factor
                result[term] = result.get(term, 0) + (-1)**p * sign * coeff
        return {t: a for t, a in result.items() if a}

    result = {}
    for s in range(1 << n):
        inside = tuple(i for i in range(n) if s & (1 << i))
        outside = [i for i in range(n) if i not in inside]
        for i in outside:
            if intrinsic:
                border = inside + (i,)
                result[s, i] = {(mask, k): (-1)**(p+len(inside))*coeff
                                for p, k in enumerate(border)
                                for mask, coeff in det(border[:p]+border[p+1:], inside).items()}
            else:
                result[s, i] = {(mask, k): coeff for k in outside
                                for mask, coeff in det(inside + (i,), inside + (k,)).items()}
    return result


def scale_relations(polys, ng, n, optional, level):
    """Finite linear sign identities valid when the variables are actual monomials."""
    forms = set()
    represented = {term for poly in polys.values() for term in poly}
    for p in polys.values():
        active = 0
        for mask, _ in p:
            active |= mask
        selectors = [0]
        if ng <= 5:
            selector = active
            while selector:
                selectors.append(selector)
                selector = (selector - 1) & active
        else:
            selectors.extend(1 << j for j in range(ng) if active & (1 << j))
        for bits in selectors:
            groups = {}
            for (mask, k), c in p.items():
                groups.setdefault(mask & bits, []).append(((mask & ~bits, k), c))
            forms.update(tuple(sorted(g)) for g in groups.values())
    for i in range(n):
        for j in range(i+1, n):
            forms.add((((0,i), 1), ((0,j), -1)))
    if level >= 2:
        base = [f for f in forms if len(f) <= 3]
        for a, f in enumerate(base):
            for h in base[:a]:
                for sign in (-1,1):
                    combo = dict(f)
                    for term, v in h:
                        combo[term] = combo.get(term, 0) + sign*v
                    terms = tuple(sorted((t,v) for t,v in combo.items() if v))
                    if 1 < len(terms) <= 4:
                        forms.add(terms)

    def expr(form, factor):
        terms = []
        for (mask, k), c in form:
            term = f"z{mask | factor}_{k}"
            if abs(c) != 1:
                term = f"(* {abs(c)} {term})"
            terms.append(term if c > 0 else f"(- {term})")
        return terms[0] if len(terms) == 1 else "(+ " + " ".join(terms) + ")"

    result = []
    for form in sorted(forms):
        if all(c > 0 for _, c in form) or all(c < 0 for _, c in form):
            continue
        used = 0
        for (mask, _), _ in form:
            used |= mask
        (first, k), _ = form[0]
        variants = {}
        for mask, j in sorted(represented):
            if j != k or first & mask != first:
                continue
            factor = mask ^ first
            if (factor & used) or any((factor | m, idx) not in represented for (m,idx),_ in form):
                continue
            variants[factor] = expr(form, factor)
        if len(variants) < 2:
            continue
        if not optional:
            for op in (">","<"):
                result.append("(assert (= " + " ".join(f"({op} {v} 0)" for v in variants.values()) + "))")
        else:
            # If all factors are positive the copies have equal signs; any zero
            # multiplier annihilates the whole form. The parent M is nonnegative.
            for i, (a, e) in enumerate(variants.items()):
                for b, h in list(variants.items())[:i]:
                    guard = " ".join(f"on{j}" for j in range(ng) if (a | b) >> j & 1)
                    for op in (">","<"):
                        result.append(f"(assert (=> (and {guard}) (= ({op} {e} 0) ({op} {h} 0))))")
    return result


def smt_query(pattern, include_subpatterns=False, linear_relaxation=False, intrinsic=False,
              scale_level=0, strict_gain=False):
    entries, ng = setup(pattern, include_subpatterns)
    n = len(entries)
    full = (1 << n) - 1
    polys = polynomials(entries, intrinsic)
    lines = ["(set-logic QF_LRA)" if linear_relaxation else "(set-logic QF_NRA)"]
    if linear_relaxation:
        monomials = sorted({m for poly in polys.values() for m in poly})
        if include_subpatterns and scale_level:
            lines.extend(f"(declare-const on{i} Bool)" for i in range(ng))
        for mask, k in monomials:
            name = f"z{mask}_{k}"
            lines.append(f"(declare-const {name} Real)")
            if not intrinsic:
                relation = ">=" if include_subpatterns and mask else ">"
                lines.append(f"(assert ({relation} {name} 0))")
                if include_subpatterns and scale_level and mask:
                    active = " ".join(f"on{j}" for j in range(ng) if mask >> j & 1)
                    lines.append(f"(assert (= (> {name} 0) (and {active})))")
        if scale_level:
            if intrinsic:
                raise ValueError("Scale-order relaxation currently requires positive equilibrium coordinates.")
            lines.extend(scale_relations(polys, ng, n, include_subpatterns, scale_level))
    else:
        for i in range(ng):
            name = f"g{i}"
            relation = ">=" if include_subpatterns else ">"
            lines.extend([f"(declare-const {name} Real)", f"(assert ({relation} {name} 0))"])
        for i in range(n if intrinsic else n-1):
            lines.append(f"(declare-const x{i} Real)")
            if not intrinsic:
                lines.append(f"(assert (> x{i} 0))")
    for (s, i), poly in polys.items():
        terms = []
        for (mask, k), coeff in sorted(poly.items()):
            if linear_relaxation:
                factors = [f"z{mask}_{k}"]
            else:
                factors = [f"g{j}" for j in range(ng) if mask & (1 << j)]
                if intrinsic or k != n - 1:
                    factors.append(f"x{k}")
            if abs(coeff) != 1 or not factors:
                factors.insert(0, str(abs(coeff)))
            term = factors[0] if len(factors) == 1 else "(* " + " ".join(factors) + ")"
            terms.append(term if coeff > 0 else f"(- {term})")
        expression = terms[0] if len(terms) == 1 else "(+ " + " ".join(terms) + ")"
        lines.append(f"(define-fun a{s}_{i} () Real {expression})")
    if intrinsic:
        for i in range(n):
            lines.append(f"(assert (> a{full ^ (1 << i)}_{i} 0))")
    for s in range(1, full):
        lines.append(f"(declare-const m{s} Bool)")
        feasible = [f"(> a{s ^ (1 << i)}_{i} 0)" for i in range(n) if s & (1 << i)]
        lines.append(f"(assert (=> m{s} (and " + " ".join(feasible) + ")))")
    lines.append("(assert (or " + " ".join(f"m{s}" for s in range(1, full)) + "))")
    for s in range(1, full):
        edges = []
        for t in range(1, full):
            if not t & ~s:  # A feasible proper sub-support cannot saturate S.
                continue
            terms = [f"m{t}"]
            cmp = ">" if strict_gain else ">="
            terms.extend(f"({cmp} a{s}_{i} 0)" for i in range(n) if t & ~s & (1 << i))
            terms.extend(f"(<= a{t}_{i} 0)" for i in range(n) if s & ~t & (1 << i))
            edges.append("(and " + " ".join(terms) + ")")
        lines.append(f"(assert (=> m{s} (or " + " ".join(edges) + ")))")
    return "\n".join([*lines, "(check-sat)", ""])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--subpatterns", action="store_true",
                        help="permit every off-diagonal magnitude to be zero, including tree arcs")
    parser.add_argument("--linear", action="store_true",
                        help="relax positive monomials to independent variables; UNSAT still certifies")
    parser.add_argument("--intrinsic", action="store_true",
                        help="use independent intrinsic growth rates and impose interior feasibility")
    parser.add_argument("--scale-level", type=int, choices=(0,1,2), default=0,
                        help="strengthen --linear with signs of positive gain multiples")
    parser.add_argument("--strict-gain", action="store_true", help="use strictly positive invasion for gains")
    parser.add_argument("pattern", help="slash-separated target rows, preceded by --")
    args = parser.parse_args()
    print(smt_query(args.pattern, args.subpatterns, args.linear, args.intrinsic,
                    args.scale_level, args.strict_gain), end="")
