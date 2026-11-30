"""Necessary joint size-biased moment and optimal support inequalities."""
from joint_size_biased import joint_size_biased_query
from ordered_mixtures import term


def optimal_size_biased_query(pattern, vertices, root):
    query = joint_size_biased_query(pattern, vertices, root, free_diagonal=True)
    body, separator, tail = query.partition("(check-sat)")
    if not separator or tail.strip():
        raise ValueError("Expected one satisfiability check at the end")
    lines = [body, "(declare-const beta Real)", "(assert (<= beta 0))"]
    scope = root[0]
    actual = {s for s in range(1, 63) if scope >> s & 1}
    for s in sorted(set(vertices) | actual):
        score = term("+", *(f"g{i}_{s}" for i in range(6)))
        if s in actual:
            lines.append(term("assert", term(">=", score, "beta")))
        if s in vertices:
            lines.append(term("assert", term("=>", f"active{s}", term("=", score, "beta"))))

    return "\n".join([*lines, "(check-sat)", ""])
