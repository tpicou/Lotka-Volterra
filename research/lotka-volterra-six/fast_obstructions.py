"""Recompute the new obstructions from the full signed matrices using exact arithmetic."""
import csv
from fractions import Fraction
from pathlib import Path

from witness_faces import block, check_faces, determinant, equilibrium, qualitative_vl, require, subsets

DIRECTORY = Path(__file__).resolve().parent


def triangle_matrix(e):
    matrix = [[-int(i == j) for j in range(6)] for i in range(6)]
    for i, a in enumerate((e, e, -e)):
        matrix[i][i+3], matrix[i+3][i] = 4*a, -7*a
    matrix[4][3], matrix[5][4], matrix[3][5] = -3, 3, 3
    return matrix


def schur_last(matrix):
    d = matrix[-1][-1]
    require(d < 0, "The scalar logistic pivot must be negative")
    return [[a - row[-1]*b/d for a, b in zip(row[:-1], matrix[-1][:-1])]
            for row in matrix[:-1]]


def reduce(matrix, size):
    b = [list(map(Fraction, row)) for row in matrix]
    while len(b) > size:
        b = schur_last(b)
    return b


def pattern(matrix):
    return "/".join("".join("+" if v > 0 else "-" if v < 0 else "0" for v in row)
                    for row in matrix)


def check_cycle(b, r, nodes, invaders, q):
    n = len(b)
    x, rates = equilibrium(b, r, range(n))
    require(min(x) > 0 and not any(rates), "Positive equilibrium")
    require(min(q) > 0, "Positive characteristic weights")
    require(all(determinant(block([[-v for v in row] for row in b], s)) > 0
                for s in subsets(frozenset(range(n)))), "Principal minors")
    for k, s in enumerate(nodes):
        x, f = equilibrium(b, r, s)
        nxt = nodes[(k+1) % len(nodes)]
        require(min(x[i] for i in s) > 0 and all(f[i] == 0 for i in s), "Cycle node")
        require(set(nxt) - set(s) == {invaders[k]} and f[invaders[k]] > 0, "Unique gain")
        require(all(f[i] < 0 for i in range(n) if i not in s and i != invaders[k]),
                "Strict transverse contraction")
        require(sum(w*f[j] for j, w in zip(invaders, q)) < 0, "Weighted characteristic row")


def main():
    with (DIRECTORY / "new-obstructions-fast.tsv").open() as stream:
        seeds = {r["name"]: r["pattern"] for r in csv.DictReader(stream, delimiter="\t")}
    for name, e in (("T1", 1), ("T2", -1)):
        a = triangle_matrix(e)
        require(pattern(a) == seeds[name], "Triangle sign matrix")
        b = reduce(a, 3)
        require(b == [[-2,-9,3], [3,-2,-9], [-9,3,-2]], "Triangle Schur complement")
        check_cycle(b, [2]*3, [[0], [1], [2]], [1,2,0], [1]*3)
        require(all(qualitative_vl(block(b, (i,(i+1)%3))) for i in range(3)), "Two-species faces")
    a = [
        [-1,0,0,0,0,2], [0,-1,0,0,-64,0], [0,0,-1,64,0,4],
        [0,0,-64,-1,0,0], [0,4,0,128,-1,0], [-4,0,0,0,16,-1],
    ]
    require(pattern(a) == seeds["F1"], "Four-saddle sign matrix")
    b = reduce(a, 4)
    require(b == [[-9,128,0,4096], [0,-257,0,-8192], [-16,256,-1,8256], [0,0,-64,-1]],
            "Four-species Schur complement")
    r = [Fraction(-51871,256), Fraction(408), Fraction(-3251,8), Fraction(1)]
    nodes = [[0,1], [0,3], [2,3], [1,2]]
    check_cycle(b, r, nodes, [3,2,1,0], [4,5,1,6])
    faces = check_faces(b, r, nodes, reduced=True)
    require(sum("graph_vertices" in f for f in faces) == 2, "Union-face certificates")

    a = [
        [-1,0,0,0,0,-96], [0,-1,0,0,0,192], [0,0,-1,32,0,-512],
        [0,0,0,-1,48,0], [64,-32,0,-192,-1,0], [0,0,6,0,1,-1],
    ]
    require(pattern(a) == seeds["F2"], "Second four-saddle sign matrix")
    b = reduce(a, 4)
    require(b == [[-6145,3072,-576,18432], [12288,-6145,1152,-36864],
                  [-32768,16384,-3073,98336], [3072,-1536,0,-9217]], "F2 Schur complement")
    r = [-981802,1964238,-5236894,491525]
    require(equilibrium(b, r, range(4))[0] == [86,462,2,5], "F2 interior equilibrium")
    invaders, q = [3,2,1,0], [1,3,53,281]
    check_cycle(b, r, nodes, invaders, q)
    characteristic = [equilibrium(b, r, s)[1] for s in nodes]
    margins = [sum(row[j]*weight for j, weight in zip(invaders, q)) for row in characteristic]
    require(margins == [Fraction(-95701,12289), Fraction(-43799892,15361),
                        Fraction(-913772,439), Fraction(-15882645,9217)], "F2 attraction margins")
    faces = check_faces(b, r, nodes, {3:[4,1], 9:[1,6], 6:[128,9]}, reduced=True)
    require([(f["graph_vertices"], f["graph_edges"]) for f in faces] ==
            [(5,7), (4,4), (5,6), (4,4)], "F2 union-face certificates")
    print("T1, T2, F1 and F2 passed their rational Schur, equilibrium, connection and attraction tests.")


if __name__ == "__main__":
    main()
