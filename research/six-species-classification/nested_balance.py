"""Balance one growth row by redistributing weight between nested resident faces."""
from generic_forced_communities import cycle_admissible
from joint_size_biased import joint_size_biased_query


def balance_pair(pattern, active, record):
    """Find a one-species addition with a single positive receiver outside both faces."""
    scope, high, _ = record
    if any(not (scope >> s & 1) for s in active) or not cycle_admissible(pattern):
        return None
    rows = pattern.split("/")
    for lower in active:
        for added in range(6):
            upper = lower | (1 << added)
            if upper == lower or upper not in active:
                continue
            column = [row[added] for row in rows]
            if column.count("+") != 1 or any(column[i] != "0" for i in range(6) if lower >> i & 1):
                continue
            receiver = column.index("+")
            if upper >> receiver & 1 or not (high[receiver] >> upper & 1):
                continue
            if all(s >> receiver & 1 for s in active if s not in (lower, upper)):
                return lower, upper, added, receiver
    return None


def balance_query(pattern, active, record):
    """Necessary unpriced first and second moments after redistributing the weights."""
    pair = balance_pair(pattern, active, record)
    if pair is None:
        raise ValueError("Nested balance hypotheses do not hold")
    _, _, added, receiver = pair
    base = joint_size_biased_query(pattern, active, record, residents=1 << receiver, free_diagonal=True)
    prefix, separator, tail = base.partition("(check-sat)")
    if not separator or tail.strip():
        raise ValueError("Expected one final satisfiability check")
    lines = [prefix, *(f"(assert active{s})" for s in active)]
    for i in range(6):
        if not any(s >> i & 1 for s in active):
            continue
        relation = ">" if i == added else "="
        lines.append(f"(assert ({relation} g{receiver}_{65 + i} 0))")
    return "\n".join([*lines, "(check-sat)", ""])
