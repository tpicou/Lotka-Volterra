"""Linear constraints for an exposed mixture and its resident-weighted population means."""
from itertools import combinations

from optimal_charts import signed_order
from optimal_size_biased import optimal_size_biased_query
from ordered_mixtures import any_of, term


def grouped_query(pattern, vertices, root, cuts=()):
    """Test all six-point mixtures in a rooted component, except verified selector sets."""
    base = optimal_size_biased_query(pattern, vertices, root)
    prefix, separator, tail = base.partition("(check-sat)")
    if not separator or tail.strip():
        raise ValueError("Expected one final satisfiability check")
    lines = [prefix]

    def impose(expression):
        lines.append(term("assert", expression))

    for node in range(64, 71):
        score = term("+", *(f"g{i}_{node}" for i in range(6)))
        same_price = term("=", score, "beta")
        impose(same_price if node == 64 else term("=>", f"occupied{node - 65}", same_price))
    for i in range(6):
        # In this chart the self-interaction magnitude is p_i*d_i and
        # the full equilibrium abundance is 1/d_i. Their product is p_i.
        price = f"input{i}_{i}_63"
        impose(term(">=", price, "1"))
        impose(term("=>", term("<", f"g{i}_64", "0"), term("=", price, "1")))
    count = term("+", *(term("ite", f"active{s}", "1", "0") for s in vertices))
    impose(term("<=", count, "6"))
    for active in cuts:
        impose(any_of(term("not", f"active{s}") if s in active else f"active{s}" for s in vertices))
    return "\n".join([*lines, "(check-sat)", ""])


def fixed_query(pattern, active, root, *, columns=True, ratios=False, midpoints=False):
    """Fix the occupied supports. Optionally compare signed sums of inputs in each donor column."""
    query = grouped_query(pattern, active, root)
    lines = [query.removesuffix("(check-sat)\n")]
    lines.extend(term("assert", f"active{s}") for s in active)
    if columns:
        column_moments(pattern, active, root[0], lines)
    if ratios or midpoints:
        ratio_moments(pattern, active, root[0], lines, midpoints)
    return "\n".join([*lines, "(check-sat)", ""])


def column_moments(pattern, active, scope, lines):
    """Signed receiver sums are common scalar multiples at states and both sorts of barycenter."""
    rows = pattern.split("/")
    root_nodes = {s for s in range(1, 63) if scope >> s & 1}
    states = sorted(set(active) | root_nodes | set(range(63, 71)))

    def abundance(j, s):
        if s == 64:
            return f"mean{j}"
        if s > 64:
            other = s - 65
            return f"second{min(other, j)}_{max(other, j)}"
        return f"x{j}_{s}" if s >> j & 1 else "0"

    for j in range(6):
        receivers = [i for i, row in enumerate(rows) if row[j] != "0"]
        present = [s for s in states if abundance(j, s) != "0"]
        for size in range(2, len(receivers) + 1):
            for group in combinations(receivers, size):
                if len({rows[i][j] for i in group}) < 2:
                    continue
                tag = "".join(map(str, group))
                values = {}
                for s in present:
                    inputs = [f"input{i}_{j}_{s}" for i in group]
                    total = term("+", *(v if rows[i][j] == "+" else term("-", v)
                                        for i, v in zip(group, inputs)))
                    name = f"column{j}_{tag}_{s}"
                    lines.append(term("define-fun", name, "()", "Real", total))
                    values[s] = name
                reference = values[63]
                for s in present:
                    if s == 63:
                        continue
                    for op in ("<", ">"):
                        # A resident-weighted mean may vanish.
                        sign = term("and", term(">", abundance(j, s), "0"), term(op, reference, "0"))
                        lines.append(term("assert", term("=", term(op, values[s], "0"), sign)))
                for s, t in combinations(present, 2):
                    signed_order(lines, abundance(j, s), abundance(j, t), values[s], values[t],
                                 term(">", reference, "0"), term("<", reference, "0"))


def ratio_moments(pattern, active, scope, lines, midpoints):
    """Compare input magnitudes at the same reference levels in every receiver row."""
    rows = pattern.split("/")
    root_nodes = {s for s in range(1, 63) if scope >> s & 1}
    states = sorted(set(active) | root_nodes | set(range(63, 71)))

    def abundance(j, s):
        if s == 64:
            return f"mean{j}"
        if s > 64:
            other = s - 65
            return f"second{min(other, j)}_{max(other, j)}"
        return f"x{j}_{s}" if s >> j & 1 else "0"

    def compare(x, y, u, v):
        for op in ("<", ">"):
            lines.append(term("assert", term("=", term(op, u, v), term(op, x, y))))

    for j in range(6):
        for i, row in enumerate(rows):
            if row[j] == "0":
                continue

            def image(s):
                return "0" if abundance(j, s) == "0" else f"input{i}_{j}_{s}"

            for ref in (63, 64):
                for s in states:
                    if s == ref or abundance(j, s) == "0":
                        continue
                    for a, b in ((1, 2), (2, 1), (1, 4), (4, 1), (2, 3), (3, 2)):
                        compare(term("*", str(a), abundance(j, s)), term("*", str(b), abundance(j, ref)),
                                term("*", str(a), image(s)), term("*", str(b), image(ref)))
            if midpoints:
                for ref in (63, 64, 65 + j):
                    for s, t in combinations(states, 2):
                        if ref in (s, t) or abundance(j, s) == abundance(j, t) == "0":
                            continue
                        compare(term("+", abundance(j, s), abundance(j, t)), term("*", "2", abundance(j, ref)),
                                term("+", image(s), image(t)), term("*", "2", image(ref)))

