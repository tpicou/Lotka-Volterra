"""Necessary blocker inequalities for every positive abundance-ratio exponent."""
from collections import defaultdict
from itertools import combinations
import re

from invasion_pivots import add_constraints
from invasion_query import polynomials, setup
from invasion_ratios import ratio_query


def exact_unit_query(pattern, pairs=False):
    """Use strictly positive arc magnitudes and a unit interior equilibrium."""
    q = ratio_query(pattern, True, "qu", pairs)
    extra = [f"(assert (> {z} 0))" for z in re.findall(r"\(declare-const (z\d+_\d+) Real\)", q)]
    # All arcs in the exact pattern are present. Their sign-definite Schur
    # paths therefore give strict order where the optional query only gives weak order.
    extra.extend(add_constraints(pattern, "q", False))
    return q.replace("(check-sat)", "\n".join(extra) + "\n(check-sat)")


def determinant(first, second, third, fourth):
    """Expand first*second - third*fourth in the actual positive monomials."""
    result = defaultdict(int)
    for sign, left, right in ((1, first, second), (-1, third, fourth)):
        for (m, i), a in left.items():
            for (n, j), b in right.items():
                # In the gain product, the union has exponent at least one,
                # and the intersection contains precisely the squared gains.
                key = (m | n, m & n, min(i, j), max(i, j))
                result[key] += sign * a * b
    return {key: value for key, value in result.items() if value}


def wedge_query(pattern, optional=False, level=0):
    """Combine all-p ratio forcing with the shared cycle and saturation query."""
    if level not in (0, 1, 2, 3):
        raise ValueError("Unsupported wedge relaxation")
    entries, _ = setup(pattern, optional)
    n = len(entries)
    full = (1 << n) - 1
    polys = polynomials(entries)
    base = ratio_query(pattern, optional, "qv" if level == 3 else "q", level == 3)
    lines = []
    moments = set()
    linear_moments = {key for poly in polys.values() for key in poly}
    if level >= 2:
        # The original positive equilibrium and all face growth rates can be
        # multiplied by a common positive constant without changing any test.
        lines.append(f"(assert (= z0_{n-1} 1))")

    def growth(s, i):
        return "0" if s >> i & 1 else f"a{s}_{i}"

    def expression(terms):
        summands = []
        for key, coeff in sorted(terms.items()):
            u, v, i, j = key
            z = f"wz{u}_{v}_{i}_{j}"
            if level >= 2 and v == 0 and j == n-1 and (u, i) in linear_moments:
                z = f"z{u}_{i}"
            elif z not in moments:
                moments.add(z)
                rel = ">=" if optional and u else ">"
                lines.extend((f"(declare-const {z} Real)", f"(assert ({rel} {z} 0))"))
            term = z if abs(coeff) == 1 else f"(* {abs(coeff)} {z})"
            summands.append(term if coeff > 0 else f"(- {term})")
        return summands[0] if len(summands) == 1 else "(+ " + " ".join(summands) + ")"

    def sign_or_expression(terms):
        if not terms:
            return 0
        if all(a > 0 for a in terms.values()) and (not optional or any(k[0] == 0 for k in terms)):
            return 1
        if all(a < 0 for a in terms.values()) and (not optional or any(k[0] == 0 for k in terms)):
            return -1
        return expression(terms) if level else None

    if level >= 2:
        for (s, i), p in polys.items():
            square = expression(determinant(p, p, {}, {}))
            lines.append(f"(assert (>= {square} 0))")
            for m, j in sorted(linear_moments):
                if m:
                    continue
                lifted = expression(determinant(p, {(m, j): 1}, {}, {}))
                for rel in (">", "<"):
                    lines.append(f"(assert (= ({rel} {lifted} 0) ({rel} a{s}_{i} 0)))")

    for i, j in combinations(range(n), 2):
        both = [s for s in range(full) if not s & ((1 << i) | (1 << j))]
        signs = {}
        for s, t in combinations(both, 2):
            d = determinant(polys[s, i], polys[t, j], polys[t, i], polys[s, j])
            sign = sign_or_expression(d)
            if isinstance(sign, str):
                symbol = f"det{i}_{j}_{s}_{t}"
                lines.append(f"(define-fun {symbol} () Real {sign})")
                sign = symbol
            signs[s, t] = sign
        for target, driver in ((i, j), (j, i)):
            missing = [s for s in range(full) if not s >> target & 1]
            violation = "(or " + " ".join(f"keep{s}" for s in missing if s >> driver & 1) + ")"
            no_exponent = [f"(and keep{s} (<= a{s}_{target} 0) (>= {growth(s,driver)} 0))"
                           for s in missing]
            for t in both:
                lines.append(f"(define-fun up{target}_{driver}_{t} () Bool "
                             f"(and keep{t} (> a{t}_{target} 0) (> a{t}_{driver} 0)))")
            for s in both:
                upper = []
                for t in both:
                    if s == t:
                        continue
                    sign = signs[min(s, t), max(s, t)]
                    orientation = (1 if s < t else -1) * (1 if target == i else -1)
                    if isinstance(sign, int) and orientation * sign > 0:
                        continue
                    condition = f"up{target}_{driver}_{t}"
                    if isinstance(sign, str):
                        rel = "<=" if orientation > 0 else ">="
                        condition = f"(and {condition} ({rel} {sign} 0))"
                    upper.append(condition)
                if upper:
                    no_exponent.append(f"(and keep{s} (< a{s}_{target} 0) (< a{s}_{driver} 0) "
                                       "(or " + " ".join(upper) + "))")
            lines.append(f"(assert (=> {violation} (or " + " ".join(no_exponent) + ")))")
    return base.replace("(check-sat)", "\n".join(lines) + "\n(check-sat)")
