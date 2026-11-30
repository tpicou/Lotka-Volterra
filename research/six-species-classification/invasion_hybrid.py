"""Look for a cyclic invasion graph after individual strict invaders have persisted."""
from invasion_query import polynomials, setup, smt_query
from invasion_pivots import add_constraints


def blocked_prefix(n):
    """A marked cycle lies over one subset and every other species has a blocker."""
    full = (1 << n) - 1
    lines = [f"(declare-const h{i} Bool)" for i in range(n)]
    for s in range(full):
        omitted = [f"(not h{i})" for i in range(n) if not s >> i & 1]
        feasible = [f"(> a{s ^ (1 << i)}_{i} 0)" for i in range(n) if s >> i & 1]
        lines.append(f"(define-fun in{s} () Bool (and {' '.join(omitted)}))")
        if s:
            lines.append(f"(assert (=> m{s} in{s}))")
        conditions = [f"in{s}", *feasible]
        lines.append(f"(define-fun eligible{s} () Bool (and {' '.join(conditions)}))")
    for i in range(n):
        blockers = [f"(and eligible{s} (<= a{s}_{i} 0))"
                    for s in range(full) if not s >> i & 1]
        lines.append(f"(assert (or h{i} {' '.join(blockers)}))")
    return "\n".join(lines)


def hybrid_query(pattern, subpatterns=False, level=0, methods="q", order_sources=None):
    """UNSAT certifies every realization by restricted-graph or sequential invasion."""
    if level not in (0, 1, 2) or not set(methods) <= set("qedvazus"):
        raise ValueError("Unsupported hybrid encoding")
    entries, _ = setup(pattern, subpatterns)
    base = smt_query(pattern, subpatterns, linear_relaxation=True, scale_level=level,
                     strict_gain=True)
    extra = [blocked_prefix(len(entries)), *add_constraints(pattern, methods, subpatterns, order_sources)]
    if "u" in methods:
        if not subpatterns:
            raise ValueError("Unit-equilibrium normalization requires free arc magnitudes.")
        # No off-diagonal tree gains have been fixed in optional mode. Positive
        # coordinate scaling by x* and positive row scaling keep the diagonal
        # equal to -1, preserve zero/signs, and send x* to the all-ones vector.
        groups={}
        for poly in polynomials(entries).values():
            for mask,j in poly:
                groups.setdefault(mask,set()).add(j)
        for mask,coords in sorted(groups.items()):
            values=[f"z{mask}_{j}" for j in sorted(coords)]
            if mask==0: values.append("1")
            if len(values)>1: extra.append("(assert (= "+" ".join(values)+"))")
    return base.replace("(check-sat)", "\n".join([*extra, "(check-sat)"]))
