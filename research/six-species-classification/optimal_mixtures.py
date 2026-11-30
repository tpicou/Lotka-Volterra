"""Linear conditions on a minimizing saturated mixture after a common price scaling."""
from ordered_mixtures import BAR, ordered_query, term


def optimal_query(pattern, active, record, log_scales=False):
    """The price-weighted growth is constant on active supports and minimized there."""
    if len(active) > 6:
        raise ValueError("Carathéodory's reduction must be applied before the query")
    query = ordered_query(pattern, active, record, False, True, log_scales=log_scales)
    prefix, separator, suffix = query.partition("(check-sat)")
    if not separator or suffix.strip():
        raise ValueError("Expected a single final satisfiability check")
    scope = record[0]
    known = sorted(set(active) | {s for s in range(1,63) if scope >> s & 1})
    lines = []
    for s in [*known,BAR]:
        total = term("+",*[f"g{i}_{s}" for i in range(6)])
        lines.append(term("define-fun",f"total{s}","()","Real",total))
    for s in known:
        relation = "=" if s in active else ">="
        lines.append(term("assert",term(relation,f"total{s}",f"total{BAR}")))
    for i in range(6):
        # The positive equilibrium started at 1. The shape of the rescaled
        # coordinate records the dual multiplier 1 + lambda_i.
        price = f"x{i}_63"
        slack = term("<",f"g{i}_{BAR}","0")
        lines.append(term("assert",term(">=",price,"1")))
        lines.append(term("assert",term("=>",slack,term("=",price,"1"))))
        if log_scales:
            lines.append(term("assert",term(">=",f"e{i}_63","0")))
            lines.append(term("assert",term("=>",slack,term("=",f"e{i}_63","0"))))
    return prefix + "\n".join([*lines,"(check-sat)",""])
