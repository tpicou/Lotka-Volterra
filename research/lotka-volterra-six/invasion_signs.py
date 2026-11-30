"""Verify sign-graph certificates for the component patterns in invasion-sign-patterns.tsv."""
from pathlib import Path


def masks(rows):
    """Use bit i for species i. Return possible positive paths via each resident support."""
    n = len(rows)
    full = (1 << n) - 1
    plus = [sum(1 << i for i in range(n) if i != k and rows[i][k] == "+") for k in range(n)]
    minus = [sum(1 << i for i in range(n) if i != k and rows[i][k] == "-") for k in range(n)]
    paths = {}
    for support in range(full + 1):
        for start in range(n):
            targets = 0

            def visit(v, unused, odd):
                nonlocal targets
                for i in range(n):
                    bit = 1 << i
                    if not unused & bit or not (plus[v] | minus[v]) & bit:
                        continue
                    new_odd = odd ^ bool(minus[v] & bit)
                    if not new_odd:
                        targets |= bit
                    if support & bit:
                        visit(i, unused ^ bit, new_odd)
            visit(start, full ^ (1 << start), False)
            paths[support, start] = targets

    positive_inputs, negative_inputs = [], []
    for s in range(full + 1):
        p = m = 0
        for k in range(n):
            if s & (1 << k):
                p |= plus[k]
                m |= minus[k]
        positive_inputs.append(p)
        negative_inputs.append(m)
    force = {}
    for s in range(full):
        for u in range(s + 1, full + 1):
            if s & ~u:
                continue
            missing = u ^ s
            could_receive = 0
            for k in range(n):
                if (1 << k) & missing:
                    could_receive |= paths[s, k]
            force[s, u] = missing & ~could_receive
    return full, positive_inputs, negative_inputs, force


def certifies(pattern):
    """Assume a strictly negative diagonal and one negative edge on every simple cycle."""
    rows = pattern.split("/")
    full, pos_input, neg_input, force = masks(rows)
    for growers in range(1, full + 1):
        if full & ~(pos_input[full] | growers):
            continue
        feasible = [s for s in range(full + 1) if not s & ~(pos_input[s] | growers)]
        proper = [s for s in feasible if s != full]
        certain = {0, full} | {1 << i for i in range(len(rows)) if growers & (1 << i)}
        nonpositive = {s: full & ~(s | pos_input[s] | growers) for s in proper}
        strict_positive = {s: force[s, full] | (growers & ~neg_input[s]) for s in proper}

        # Keep each possible edge and record other supports that its losses
        # preclude from being feasible in the same realization.
        edges = {s: [] for s in proper}
        for s in proper:
            for t in proper:
                gain, loss = t & ~s, s & ~t
                if not gain or gain & nonpositive[s] or loss & strict_positive[t]:
                    continue
                nonpositive_at_t = loss | nonpositive[t]
                excluded = {u for u in feasible if u != t and not t & ~u
                            and (not (u ^ t) & ~nonpositive_at_t
                                 or force[t, u] & nonpositive_at_t)}
                if excluded & (certain | {s, t}):
                    continue
                edges[s].append((t, sum(1 << u for u in excluded)))

        def possible_cycle(start, second, previous, last, used, blocked, length):
            for nxt, extra in edges[last]:
                bit = 1 << nxt
                # A species lost on entry to last cannot grow strictly on exit
                # from the very same support. Check the wraparound at start too.
                if (previous & nxt & ~last or nxt < start or blocked & bit
                        or extra & (used | bit)):
                    continue
                if nxt == start:
                    if length >= 3 and not last & second & ~start:
                        return True
                elif not used & bit and possible_cycle(start, nxt if length == 1 else second,
                                                       last, nxt, used | bit, blocked | extra,
                                                       length + 1):
                    return True
            return False

        if any(possible_cycle(s, s, 0, s, 1 << s, 0, 1) for s in proper):
            return False
    return True


def listed_patterns():
    lines = Path(__file__).with_name("invasion-sign-patterns.tsv").read_text().splitlines()
    if lines[0] != "pattern":
        raise ValueError("Unexpected certificate table header")
    return lines[1:]


if __name__ == "__main__":
    from classify import cycles
    entries = listed_patterns()
    for pattern in entries:
        rows = pattern.split("/")
        n = len(rows)
        if (n not in (5, 6) or any(len(row) != n or row[i] != "-" for i, row in enumerate(rows))
                or any(signs.count("-") != 1 for _, signs in cycles(rows, range(n)))):
            raise ValueError("Invalid certificate input: " + pattern)
        if not certifies(pattern):
            raise ValueError("Possible invasion cycle remains: " + pattern)
    print("%d component certificates have no possible strict-gain invasion cycle." % len(entries))
