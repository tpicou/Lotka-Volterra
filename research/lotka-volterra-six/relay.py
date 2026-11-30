"""Construct admissible six-species obstructions by splitting incident arcs.

Patterns use recipient rows, '/' row separation and simultaneous relabelling.
The IDs identify a five-species parent, its copied input/output, and the sign
of the common arc. All uses of a pattern permit extra signed interactions.
"""
from itertools import combinations, permutations
from pathlib import Path
import runpy


def encode(matrix, order):
    signs = {-1: "-", 0: "0", 1: "+"}
    return "/".join("".join(signs[matrix[i][j]] for j in order) for i in order)


def relay_patterns():
    data = runpy.run_path(str(Path(__file__).resolve().parents[1] / "lotka-volterra" / "verify.py"))
    result = {}
    seen = set()
    for k, motif in enumerate(data["MOTIFS"], 1):
        original = [[{"0": 0, "+": 1, "-": -1}[s] for s in row] for row in motif.split("/")]
        for common in range(5):
            for kind in ("out", "in"):
                edges = [(i, common) if kind == "out" else (common, i)
                         for i in range(5) if i != common]
                edges = [(i, j) for i, j in edges if original[i][j]]
                for size in range(1, len(edges) + 1):
                    for subset in combinations(edges, size):
                        for sign in (1, -1):
                            mat = [row + [0] for row in original] + [[0] * 5 + [-1]]
                            for i, j in subset:
                                a, mat[i][j] = mat[i][j], 0
                                mat[5][j], mat[i][5] = ((sign, a * sign) if kind == "out"
                                                        else (a * sign, sign))
                            try:
                                data["cycles"](mat)
                            except ValueError:
                                continue
                            pattern = encode(mat, range(6))
                            if pattern in seen:
                                continue
                            seen.update(encode(mat, order) for order in permutations(range(6)))
                            others = "".join(str((i if kind == "out" else j) + 1) for i, j in subset)
                            name = f"M{k}-{kind}{common + 1}-{others}-{'pos' if sign > 0 else 'neg'}"
                            result[name] = pattern
    return result


if __name__ == "__main__":
    import json
    print(json.dumps(relay_patterns(), indent=2))
