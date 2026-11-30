"""Rational linear necessary conditions for a saturated mixture of feasible equilibria."""
from itertools import combinations, product

from ordered_mixtures import BAR, any_of, ordered_query, term


def size_biased_query(pattern, active, root, residents=0):
    """Normalize each occupied abundance coordinate to unit mean.

    With this normalization, size bias by species i assigns weights w_s X_i(s)
    to the i-resident supports. Its j-th coordinate is the symmetric raw second
    moment of species i and j. Every actual saturated mixture gives a model.
    """
    rows = pattern.split("/")
    lines = [ordered_query(pattern, active, root).removesuffix("(check-sat)\n")]
    occupied = tuple(i for i in range(6) if any(s >> i & 1 for s in active))
    physical = sorted(set(active) | {s for s in range(1,63) if root[0] >> s & 1} | {0, 63, BAR})

    def impose(formula):
        lines.append(term("assert", formula))

    def variable(name):
        lines.append(term("declare-const", name, "Real"))
        return name

    def equal(left, right):
        impose(term("=", left, right))

    def orders(left, right, scaled_left, scaled_right):
        for op in ("<", ">"):
            equal(term(op, left, right), term(op, scaled_left, scaled_right))

    def bounds(barycenter, observations):
        observations = tuple(observations)
        equal(any_of(term(">", x, barycenter) for x in observations),
              any_of(term("<", x, barycenter) for x in observations))

    def abundance(j, s):
        present = j in occupied if s == BAR else s >> j & 1
        return f"x{j}_{s}" if present else "0"

    def input_at(h, j, s):
        x = abundance(j, s)
        return x if h == j or x == "0" else f"u{h}_{j}_{s}"

    for i in occupied:
        equal(abundance(i, BAR), "1")
    for i in range(6):
        if residents >> i & 1:
            equal(f"g{i}_{BAR}", "0")

    moment = {}
    for i in range(6):
        for j in range(i,6):
            value = "0"
            if any(s >> i & s >> j & 1 for s in active):
                value = variable(f"second{i}_{j}")
                impose(term(">", value, "0"))
            moment[i,j] = moment[j,i] = value

    # The same positive interaction magnitude acts on ordinary coordinates
    # and on the coordinates of every size-biased mean.
    tilted_input = {}
    for j in range(6):
        for h in range(6):
            if rows[h][j] == "0":
                continue
            previous = [(abundance(j,s),input_at(h,j,s)) for s in physical if abundance(j,s) != "0"]
            for i in occupied:
                raw = moment[i,j]
                scaled = raw
                if h != j and raw != "0":
                    scaled = variable(f"biased{h}_{j}_{i}")
                    impose(term(">", scaled, "0"))
                    for old, scaled_old in previous:
                        orders(raw, old, scaled, scaled_old)
                    previous.append((raw, scaled))
                tilted_input[h,j,i] = scaled

    for i in occupied:
        support = tuple(s for s in active if s >> i & 1)
        for h in range(6):
            if h in occupied and i < h and (rows[i][h] != "0" or rows[h][i] != "0"):
                # The normalization gives Cov(X_i, X_h) = E[X_i X_h] - 1.
                equal(f"c{h}_{i}_pos", term(">", moment[i,h], "1"))
                equal(f"c{h}_{i}_neg", term("<", moment[i,h], "1"))
            bounds(moment[i,h], (abundance(h,s) for s in support))
            signed = [tilted_input[h,j,i] if sign == "+" else term("-", tilted_input[h,j,i])
                      for j, sign in enumerate(rows[h]) if sign != "0"]
            growth = term("+", f"r{h}", *signed)
            bounds(growth, (f"g{h}_{s}" for s in support))
            if i == h:
                equal(growth, "0")
        impose(term(">=", moment[i,i], "1"))
        equal(term(">", moment[i,i], "1"),
              any_of(term("distinct", abundance(i,s), "1") for s in active))

    # For each of these fixed coefficient vectors v, E[(v.X)^2] >= E[v.X]^2.
    for size in (2,3):
        for indices in combinations(occupied,size):
            for tail in product((-1,1), repeat=size-1):
                signs = (1, *tail)
                entries = [moment[i,j] if signs[k] == signs[l] else term("-", moment[i,j])
                           for k,i in enumerate(indices) for l,j in enumerate(indices)]
                impose(term(">=", term("+", *entries), str(sum(signs)**2)))
    return "\n".join([*lines, "(check-sat)", ""])
