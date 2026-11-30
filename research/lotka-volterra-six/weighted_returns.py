"""Necessary linear identities for positive occupation weights at a return point."""
from itertools import combinations

from ordered_mixtures import BAR, ordered_query, term


def weighted_return_query(pattern, active, root, residents):
    """Every actual return on these supports supplies values for the lifted inputs."""
    rows = pattern.split("/")
    query = ordered_query(pattern, active, root)
    prefix, separator, suffix = query.partition("(check-sat)")
    if not separator or suffix.strip():
        raise ValueError("Expected one final satisfiability query")
    lines = [prefix]

    def variable(name):
        lines.append(term("declare-const", name, "Real"))
        return name

    def require(expression):
        lines.append(term("assert", expression))

    def same_order(a, b, u, v):
        for comparison in ("<", ">"):
            require(term("=", term(comparison, a, b), term(comparison, u, v)))

    def sum_is(values, target):
        require(term("=", term("+", *values), target))

    positive = {j for j in range(6) if any(s >> j & 1 for s in active)}
    abundance, input_value, offset = {}, {}, {}
    for i in range(6):
        for s in active:
            # Represents w_s r_i, with w_s strictly positive.
            offset[i, s] = variable(f"offset{i}_{s}")
            same_order(offset[i, s], "0", f"r{i}", "0")
            if s >> i & 1:
                abundance[i, s] = variable(f"wx{i}_{s}")
                require(term(">", abundance[i, s], "0"))
            else:
                abundance[i, s] = "0"
        sum_is((offset[i, s] for s in active), f"r{i}")
        sum_is((abundance[i, s] for s in active), f"x{i}_{BAR}" if i in positive else "0")

    for i, row in enumerate(rows):
        for j, sign in enumerate(row):
            if sign == "0":
                continue
            present = [s for s in active if s >> j & 1]
            for s in active:
                if i == j or s not in present:
                    input_value[i, j, s] = abundance[j, s]
                else:
                    input_value[i, j, s] = variable(f"wu{i}_{j}_{s}")
                    require(term(">", input_value[i, j, s], "0"))
            # Row normalization sets the magnitude of the self-interaction to one.
            mean_input = f"x{j}_{BAR}" if i == j else f"u{i}_{j}_{BAR}"
            sum_is((input_value[i, j, s] for s in active), mean_input if j in positive else "0")
            if i != j:
                for s, t in combinations(present, 2):
                    same_order(abundance[j, s], abundance[j, t],
                               input_value[i, j, s], input_value[i, j, t])
        rates = []
        for s in active:
            terms = [input_value[i, j, s] if sign == "+" else term("-", input_value[i, j, s])
                     for j, sign in enumerate(row) if sign != "0"]
            rate = f"weighted_growth{i}_{s}"
            lines.append(term("define-fun", rate, "()", "Real", term("+", offset[i, s], *terms)))
            same_order(rate, "0", f"g{i}_{s}", "0")
            rates.append(rate)
        sum_is(rates, f"g{i}_{BAR}")
        if residents >> i & 1:
            require(term("=", f"g{i}_{BAR}", "0"))
    return "\n".join([*lines, "(check-sat)", ""])
