"""Recompute the six-species certificate using only exact standard-library arithmetic.

Run with --details to print every feasible proper support and invasion rate of
the difficult connection face, plus an independently computed topological order.
"""
import argparse
from fractions import Fraction as Q
from graphlib import TopologicalSorter
from itertools import combinations, permutations
from math import prod


# Matrices use target rows and source columns. Species labels in output are 1-based.
A = [
    [-1, 1, 2, 0, 0, 0],
    [-2, -2, 0, 12, 0, 0],
    [-1, 0, -1, 0, 0, 0],
    [0, 0, 0, -1, -24, 0],
    [0, 0, 0, 0, -1, 1],
    [0, 12, 0, 0, 0, -1],
]
R = [1, 3, 3, 1, -3, 1]
CONTROL = [
    [-1, 1, 2, 0, 0], [-2, -2, 0, 12, 0], [-1, 0, -1, 0, 0],
    [0, 0, 0, -1, -24], [0, 12, 0, 0, -1],
]
# Section 6 and ancillary hks_certificates_data.jl, arXiv:2610.38374v3.
MOTIFS = [
    "-++00/--0+0/-0-00/000--/0+00-",
    "-++00/0-++0/-0-00/000--/0+00-",
    "-++00/0-00-/-0--0/00+-0/+000-",
    "-0+00/0-++0/-0-++/0-0-0/00-0-",
]


def check(condition, message):
    if not condition:
        raise ValueError(message)


def support(digits):
    return frozenset(int(digit) - 1 for digit in digits)


def label(indices):
    return "".join(str(i + 1) for i in sorted(indices)) or "{}"


def subsets(indices):
    for size in range(len(indices) + 1):
        for subset in combinations(sorted(indices), size):
            yield frozenset(subset)


def determinant(matrix):
    # Cofactor expansion with integer/rational arithmetic, including det([])=1.
    if not matrix:
        return 1
    return sum((-1)**j * entry * determinant([row[:j] + row[j+1:] for row in matrix[1:]])
               for j, entry in enumerate(matrix[0]) if entry)


def block(matrix, indices):
    order = sorted(indices)
    return [[matrix[i][j] for j in order] for i in order]


def equilibrium(matrix, growth, indices):
    """Unique solution on the coordinate plane. Also returns infeasible solutions."""
    order = sorted(indices)
    resident = block(matrix, indices)
    denominator = determinant(resident)
    check(denominator != 0, f"Singular resident block {label(indices)}")
    point = [Q(0)] * len(matrix)
    for column, species in enumerate(order):
        numerator = [row.copy() for row in resident]
        for k, i in enumerate(order):
            numerator[k][column] = -growth[i]
        point[species] = Q(determinant(numerator), denominator)
    rates = [r + sum(a*x for a, x in zip(row, point)) for r, row in zip(growth, matrix)]
    check(all(rates[i] == 0 for i in indices), "Nonzero resident growth")
    return point, rates


def cycles(matrix):
    result = {}
    for size in range(2, len(matrix) + 1):
        for path in permutations(range(len(matrix)), size):
            if path[0] != min(path):
                continue
            edges = [matrix[target][source] for source, target in zip(path, path[1:] + path[:1])]
            if all(edges):
                check(sum(value < 0 for value in edges) == 1, f"C1/C2 failure at {path}")
                result[tuple(i + 1 for i in path)] = prod(edges)
    return result


def embeddings(pattern, host):
    required = [(i, j, 1 if sign == "+" else -1)
                for i, row in enumerate(pattern.split("/"))
                for j, sign in enumerate(row) if sign != "0"]
    return [p for p in permutations(range(len(host)), 5)
            if all(host[p[i]][p[j]] * sign > 0 for i, j, sign in required)]


def check_graph():
    check(all(A[i][i] < 0 for i in range(6)), "Diagonal")
    check(cycles(A) == {(1, 2): -2, (1, 3): -2, (2, 6, 5, 4): -3456}, "Cycle inventory")
    check(embeddings(MOTIFS[0], CONTROL), "Published control missing M1")
    for motif in MOTIFS:
        # A relabelled six-vertex host with additional edges at every wildcard.
        order = (4, 1, 5, 0, 3)
        host = [[1] * 6 for _ in range(6)]
        for i, row in enumerate(motif.split("/")):
            for j, sign in enumerate(row):
                if sign != "0":
                    host[order[i]][order[j]] = 1 if sign == "+" else -1
        check(order in embeddings(motif, host), "Relabelled superpattern missed")
        check(not embeddings(motif, A), "Witness contains a forbidden motif")
    print("C1/C2 verified on 3 directed cycles; 0 embeddings in 4 x 720 injections.")


def check_vl(matrix, indices, weights):
    resident = block(matrix, indices)
    check(len(weights) == len(resident) and min(weights) > 0, "Invalid VL weights")
    sym = [[-weights[i]*a - weights[j]*resident[j][i] for j, a in enumerate(row)]
           for i, row in enumerate(resident)]
    check(all(determinant(block(sym, range(k))) > 0 for k in range(1, len(sym)+1)),
          f"VL certificate failed on face {label(indices)}")


def check_hard_face(matrix, growth, face, details):
    vertices = {}
    for indices in subsets(face):
        point, rates = equilibrium(matrix, growth, indices)
        if all(point[i] > 0 for i in indices):
            check(indices != face, "Unexpected equilibrium in open hard face")
            check(all(rates[i] != 0 for i in face - indices), "Degenerate invasion")
            vertices[indices] = rates
            if details:
                print(" ", label(indices), "x =", [str(point[i]) for i in sorted(indices)],
                      "absent rates =", {i+1: str(rates[i]) for i in sorted(face-indices)})
    graph = TopologicalSorter()
    for indices in vertices:
        graph.add(indices)
    edges = 0
    for s, t in permutations(vertices, 2):
        if all(vertices[s][i] > 0 for i in t-s) and all(vertices[t][i] < 0 for i in s-t):
            graph.add(t, s)
            edges += 1
    order = list(graph.static_order())  # Raises CycleError on any directed cycle.
    print(f"Hard face {label(face)}: {len(order)} feasible proper supports, {edges} edges, DAG.")
    if details:
        print(" Topological order:", ", ".join(map(label, order)))


def check_extinction_identity():
    # On x3=0, this linear combination of per-capita growth rates is the
    # logarithmic derivative of x1^144 x4 / (x2^72 x5^24 x6^24).
    weights = [144, -72, 0, 1, -24, -24]
    constant = sum(w*r for w, r in zip(weights, R))
    slopes = [sum(w*row[j] for w, row in zip(weights, A)) for j in range(6)]
    check(constant == -23, "Constant term of logarithmic derivative")
    check([slopes[j] for j in (0, 1, 3, 4, 5)] == [0, 0, -865, 0, 0],
          "Logarithmic derivative on x3=0")
    print("On x3=0, the logarithmic derivative is exactly -23 - 865*x4.")


def check_dynamics(matrix, growth, cycle, vl_weights, interior, details):
    species = frozenset(range(len(matrix)))
    x, _ = equilibrium(matrix, growth, species)
    check(min(x) > 0 and x == [Q(v, 10376) for v in interior], "Interior equilibrium")
    invaders = [3, 1, 4, 2]  # 4, 2, 5, 3 in 1-based notation
    characteristic = []
    expected_points = [
        [Q(7,3), 0, Q(2,3), 0, 0], [Q(7,3), 0, Q(2,3), 1, 0],
        [Q(17,4), Q(13,4), 0, 1, 0], [Q(5,4), Q(1,4), 0, 0, 1],
    ]
    for step, source in enumerate(cycle):
        target = cycle[(step+1) % len(cycle)]
        face = source | target
        point, rates = equilibrium(matrix, growth, source)
        expected = expected_points[step]
        if len(matrix) == 6:
            expected = expected + [1 + 12*expected[1]]
        check(point == expected, f"Equilibrium coordinates on {label(source)}")
        _, target_rates = equilibrium(matrix, growth, target)
        check(min(point[i] for i in source) > 0, "Infeasible cycle node")
        gained = target - source
        check(face < species and gained == {invaders[step]}, "Wrong connection face or invader")
        check(rates[invaders[step]] > 0 and all(rates[i] < 0 for i in species-source-gained),
              "Source is not singly invadable")
        check(all(target_rates[i] < 0 for i in face-target), "Target not saturated")
        # Three full-face VL certificates; step 2 instead certifies its target
        # and invokes Lemma 3.2. Every resident block is a principal subblock
        # of a certified VL block (checked explicitly below).
        certified = target if step == 2 else face
        check_vl(matrix, certified, vl_weights[step])
        if step == 2:
            check_hard_face(matrix, growth, face, details)
        characteristic.append([rates[i] for i in invaders])
        if details:
            print(f" F{label(source)}: point {tuple(map(str, point))},",
                  "invasion row (4,2,5,3)", tuple(map(str, characteristic[-1])))
    certified_faces = [s | cycle[(k+1) % 4] if k != 2 else cycle[3] for k, s in enumerate(cycle)]
    check(all(any(s <= f for f in certified_faces) for s in cycle), "Uncertified resident block")
    check(characteristic == [[1, Q(-5,3), -2, 0], [0, Q(31,3), -2, 0],
                             [0, 0, 37, Q(-5,4)], [-23, 0, 0, Q(7,4)]],
          "Characteristic matrix differs from the published control")
    p = [-200, -17, -88, -2620]
    margins = [sum(a*b for a, b in zip(row, p)) for row in characteristic]
    check(margins == [Q(13,3), Q(1,3), 19, 15], "Hofbauer attraction certificate")
    print("Interior equilibrium, four connection hypotheses and Cp = (13/3, 1/3, 19, 15) verified.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--details", action="store_true")
    args = parser.parse_args()
    check_graph()
    cycle = list(map(support, ("13", "134", "124", "125")))
    interior = [24797, 1759, 6331, 1832, 356]
    print("Published five-species control")
    check_dynamics(CONTROL, [1, 3, 3, 1, -2], cycle,
                   [[1,2,1], [1,Q(1,2),2,10], [1,Q(1,2),Q(1,48)],
                    [1,Q(1,2),2,Q(1,48)]], interior, args.details)
    print("Six-species witness")
    check_extinction_identity()
    check_dynamics(A, R, [s | {5} for s in cycle],
                   [[1,2,1,1], [1,Q(1,2),2,36,Q(1,144)], [1,Q(1,2),Q(1,144),Q(1,144)],
                    [1,Q(1,2),2,Q(1,144),Q(1,144)]], interior + [31484], args.details)


if __name__ == "__main__":
    main()
