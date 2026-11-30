"""Enumerate sign-compatible superpatterns of the six-species counterexample.

Rows are recipients. Run with Python 3.9+; no third-party dependencies.
Orbit sizes and counts are for simultaneous row/column permutations.
"""
import argparse
import json
import runpy
from collections import Counter
from itertools import permutations, product
from math import factorial
from pathlib import Path


seed = runpy.run_path(str(Path(__file__).resolve().parents[1] / "lotka-volterra" / "verify.py"))
n = 6
vertices = range(n)


def canonical(matrix):
    # Any isomorphism maps each signed degree class to the same degree class.
    groups = {}
    for i in vertices:
        row, col = matrix[i], [r[i] for r in matrix]
        signature = (row.count(1), row.count(-1), col.count(1), col.count(-1))
        groups.setdefault(signature, []).append(i)
    best = None
    automorphisms = 0
    for blocks in product(*(permutations(groups[s]) for s in sorted(groups))):
        order = sum(blocks, ())
        key = bytes(matrix[i][j] + 1 for i in order for j in order if i != j)
        if best is None or key < best:
            best, automorphisms = key, 1
        elif key == best:
            automorphisms += 1
    return best, factorial(n) // automorphisms


def legal_signs(matrix, row, col):
    # Adding col -> row closes every old simple path row -> col.
    negative_counts = set()

    def visit(i, seen, count):
        if i == col:
            negative_counts.add(count)
            return
        for j in vertices:
            sign = matrix[j][i]
            if sign and not seen & (1 << j):
                visit(j, seen | (1 << j), count + (sign < 0))

    visit(row, 1 << row, 0)
    return [s for s in (1, -1) if all(k + (s < 0) == 1 for k in negative_counts)]


def enumerate_extensions(pattern=None, previously_obstructed=None):
    if pattern is None:
        matrix = [[(a > 0) - (a < 0) for a in row] for row in seed["A"]]
    else:
        matrix = [[{"0": 0, "-": -1, "+": 1}[a] for a in row] for row in pattern.split("/")]
    if previously_obstructed is None:
        previously_obstructed = lambda entries: any(
            seed["embeddings"](motif, entries) for motif in seed["MOTIFS"])
    candidates = [(i, j) for i in vertices for j in vertices
                  if not matrix[i][j] and legal_signs(matrix, i, j)]
    classes = {}
    fixed_seed = Counter()

    def visit(start, added):
        fixed_seed[added] += 1
        key, size = canonical(matrix)
        if key not in classes:
            has_old = previously_obstructed(matrix)
            classes[key] = (added, size, has_old)
        for pos in range(start, len(candidates)):
            i, j = candidates[pos]
            for sign in legal_signs(matrix, i, j):
                matrix[i][j] = sign
                visit(pos + 1, added + 1)
                matrix[i][j] = 0

    visit(0, 0)
    levels = []
    for k in sorted(fixed_seed):
        level = [(size, old) for added, size, old in classes.values() if added == k]
        levels.append(dict(added=k, fixed_embedding=fixed_seed[k], classes=len(level),
                           labelled=sum(size for size, _ in level),
                           old_motif_free_classes=sum(not old for _, old in level),
                           old_motif_free_labelled=sum(size for size, old in level if not old)))
    return {"by_added_arc_count": levels,
            "total": {col: sum(row[col] for row in levels) for col in levels[0] if col != "added"}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", help="Named six-species obstruction to extend. "
                       "The overlap then uses all earlier unrestricted generators.")
    args = parser.parse_args()
    if args.seed:
        from classify import (MOTIFS, SIX, RELAYS, NEW_OBSTRUCTIONS, FAST_OBSTRUCTIONS,
                              TERMINAL_OBSTRUCTIONS, embedding)
        named = {**FAST_OBSTRUCTIONS, **TERMINAL_OBSTRUCTIONS}
        if args.seed not in named:
            parser.error("Unknown seed")
        prior = [*MOTIFS, SIX, *RELAYS.values(), *NEW_OBSTRUCTIONS.values()]
        for name, pattern in named.items():
            if name == args.seed:
                break
            prior.append(pattern)
        def overlaps(entries):
            rows = tuple("".join("-0+"[sign+1] for sign in row) for row in entries)
            return any(embedding(p, rows) for p in prior)
        result = enumerate_extensions(named[args.seed], overlaps)
    else:
        result = enumerate_extensions()
    print(json.dumps(result, indent=2))
