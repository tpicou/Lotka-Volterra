"""Exact checks for the relay family. Requires Python 3.9 or newer."""
import argparse
import csv
from fractions import Fraction as F
from itertools import combinations, permutations
from pathlib import Path


def check(condition, message):
    if not condition:
        raise ValueError(message)


def realization(m):
    """Core coordinates first, then relay coordinates in path order."""
    n = 5 + m
    matrix = [[-1 if i == j else 0 for j in range(n)] for i in range(n)]
    matrix[1][1] = -2
    growth = [1, 3, 3, 1, -(m + 2)] + [1] * m
    for i, j, value in [(0, 1, 1), (0, 2, 2), (1, 0, -2), (1, 3, 12),
                        (2, 0, -1), (3, 4, -24)]:
        matrix[i][j] = value
    path = [1, *range(5, n), 4]
    for index, (source, target) in enumerate(zip(path, path[1:])):
        matrix[target][source] = 12 if index == 0 else 1
    return matrix, growth


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def simple_cycles(matrix):
    """Return simple directed cycles, each starting at its least vertex."""
    n = len(matrix)
    outgoing = [[i for i in range(n) if i != j and matrix[i][j]]
                for j in range(n)]

    def extend(path):
        for v in outgoing[path[-1]]:
            if v == path[0]:
                yield path
            elif v > path[0] and v not in path:
                yield from extend(path + (v,))

    return [cycle for v in range(n) for cycle in extend((v,))]


def lift(core, m):
    return [*core, *(j + 12 * core[1] for j in range(1, m + 1))]


NODES = [
    ([F(7, 3), 0, F(2, 3), 0, 0], [0, F(-5, 3), 0, 1, -2]),
    ([F(7, 3), 0, F(2, 3), 1, 0], [0, F(31, 3), 0, 0, -2]),
    ([F(17, 4), F(13, 4), 0, 1, 0], [0, 0, F(-5, 4), 0, 37]),
    ([F(5, 4), F(1, 4), 0, 0, 1], [0, 0, F(7, 4), -23, 0]),
]


def verify_length(m):
    a, r = realization(m)
    n = len(a)
    cycles = simple_cycles(a)
    # These intersecting directed cycles cover every vertex, proving connectivity.
    relay_loop = (1, *range(5, n), 4, 3)
    check(set(cycles) == {(0, 1), (0, 2), relay_loop}, f"directed cycles at m={m}")
    for cycle in cycles:
        edges = zip(cycle, cycle[1:] + cycle[:1])
        check(sum(a[j][i] < 0 for i, j in edges) == 1, "cycle signs")

    core = [F(x, 10376) for x in (24797, 1759, 6331, 1832, 356)]
    interior = lift(core, m)
    check(min(interior) > 0 and all(dot(row, interior) + ri == 0
          for row, ri in zip(a, r)), f"interior equilibrium at m={m}")

    margins = []
    for core, expected in NODES:
        y = lift(core, m)
        rates = [dot(row, y) + ri for row, ri in zip(a, r)]
        check(rates == expected + [0] * m, f"boundary rates at m={m}")
        check(all(z > 0 for z in y[5:]), "relay positivity")
        weights = [200, 17, 88, 2620]
        margins.append(dot([rates[i] for i in (3, 1, 4, 2)], weights))
    check(margins == [F(-13, 3), F(-1, 3), -19, -15], "attraction certificate")

    # First telescope f5 and the relay rates, then check the hard-face log identity.
    telescope_rows = a[4:]
    check(sum(r[4:]) == -2 and
          [sum(column) for column in zip(*telescope_rows)] == [0, 12, 0, 0, -1] + [0] * m,
          f"relay rate cancellation at m={m}")
    weights = [144, -72, 0, 1, -24] + [-24] * m
    check(dot(weights, r) == -23, "log certificate constant")
    combined = [dot(weights, col) for col in zip(*a)]
    check(combined == [0, 0, 288, -865, 0] + [0] * m,
          f"log certificate coefficients at m={m}")
    return n


def submatrix(matrix, indices):
    return [[matrix[i][j] for j in indices] for i in indices]


def check_broken_loop_graphs():
    """Inspect every edge subset in three small hosts, including disconnected graphs."""
    count = 0
    for m in range(3):
        a, _ = realization(m)
        n = len(a)
        arcs = [(i, j) for i, row in enumerate(a) for j, value in enumerate(row)
                if i != j and value]
        for size in range(len(arcs) + 1):
            for kept in combinations(arcs, size):
                matrix = [[a[i][i] if i == j else 0 for j in range(n)] for i in range(n)]
                for i, j in kept:
                    matrix[i][j] = a[i][j]
                cycles = simple_cycles(matrix)
                if any(len(c) == m + 3 for c in cycles):
                    continue
                check(all(c in ((0, 1), (0, 2)) for c in cycles), "unexpected cycle")
                count += 1
    return count


def signs(matrix):
    return "/".join("".join("+" if a > 0 else "-" if a < 0 else "0" for a in row)
                    for row in matrix)


def embeds(pattern, matrix):
    rows = pattern.split("/")
    arrows = [(i, j, 1 if sign == "+" else -1)
              for i, row in enumerate(rows) for j, sign in enumerate(row)
              if i != j and sign != "0"]
    for order in permutations(range(len(matrix)), len(rows)):
        if all(matrix[order[i]][order[j]] * sign > 0 for i, j, sign in arrows):
            return True
    return False


def check_catalogue(directory):
    from sys import path
    directory = directory.resolve()
    with (directory / "minimal-obstructions.tsv").open(encoding="ascii", newline="") as f:
        catalogue = list(csv.DictReader(f, delimiter="\t"))
    check(len(catalogue) == 49, "expected 49 catalogue entries")
    expected = [["M1"], ["M1-out2-5-pos"], []]
    for m, known in enumerate(expected):
        matrix, _ = realization(m)
        matches = [row["name"] for row in catalogue if embeds(row["recipient_rows"], matrix)]
        check(matches == known, f"catalogue control at m={m}: {matches}")

    # Run the public classifier only on inputs in its six-species domain.
    path.insert(0, str(directory))
    from classify import classify
    matrix, _ = realization(2)
    for subset in combinations(range(7), 6):
        verdict = classify(signs(submatrix(matrix, subset)), minimal_rule=True)["verdict"]
        check(verdict == "qualitatively permanent", f"six-vertex restriction {subset}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--six-project", type=Path,
                        default=Path(__file__).resolve().parents[1] / "six-species-classification",
                        help="six-species catalogue directory (default: the sibling project)")
    args = parser.parse_args()
    lengths = (0, 1, 2, 3, 4, 5, 8, 16, 32, 64)
    for length in lengths:
        verify_length(length)
    print(f"Equilibria, cycles, invasion rates, attraction margins and relay identities passed for m={lengths}.")
    checked = check_broken_loop_graphs()
    check(checked == 848, "broken-loop edge subset count")
    print(f"Checked {checked} broken-loop edge subsets at m=0, 1, 2.")
    check_catalogue(args.six_project)
    print("Catalogue controls passed for 5, 6 and 7 species. All seven deletions passed.")


if __name__ == "__main__":
    main()
