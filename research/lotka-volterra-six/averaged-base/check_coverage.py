"""Check boundary support placement for the zero-input averaged six-species class."""

import argparse
from itertools import combinations
from pathlib import Path
import sys

shared = Path(__file__).resolve().parents[1] / "continuation/profile-a-uvw-localization-2026-11-29"
sys.path.insert(0, str(shared))
import check_localization as cnf


def matrix():
    arcs, negative = 0x4E4509620, 0x440500400

    def entry(i, j):
        bit = 1 << (6 * j + i)
        if i == j or negative & bit:
            return -1
        return int(bool(arcs & bit))

    return [[entry(i, j) for j in cnf.SPECIES] for i in cnf.SPECIES]


def subsets(pool):
    for n in range(1, len(pool) + 1):
        yield from combinations(pool, n)


def placement(base, *, ordinary_only=False):
    formula = cnf.Formula(base)
    cnf.weak_graph(formula, True)
    cnf.compensated(formula, lambda _: [])
    for s in cnf.BOUNDARY:
        formula.add_clause(("chosenValid", s), -cnf.chosen(s), cnf.active(s))

    # A row excludes an exact set of occupied supports satisfying all its
    # nonpositive-growth guards. A false guard therefore satisfies the clause.
    rows = {}
    for extra in (45, 53):
        for source in subsets((37, 39, extra)):
            for terminal in subsets((28, 29, 60)):
                rows[tuple(sorted((43, 58, *source, *terminal)))] = ()
    if len(rows) != 77:
        raise ValueError("Incorrect averaged-family support inventory")
    for supports, terminal in [((53, 54, 60), 60), ((28, 53, 54), 28), ((28, 29, 53, 54), 28)]:
        rows[supports] = ((54, 0), (53, 3), (terminal, 1))

    for i, (supports, guards) in enumerate(sorted(rows.items())):
        if ordinary_only and guards:
            continue
        outside = [-cnf.chosen(s) if s in supports else cnf.chosen(s) for s in cnf.BOUNDARY]
        formula.add_clause(("outsideRoot", i), *outside, *(cnf.atom(s, j, 1) for s, j in guards))
    return formula


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solver", default="cadical")
    parser.add_argument("--output", type=Path, help="Write trimmed DIMACS, rule witnesses and LRAT")
    parser.add_argument("--lean", help="Replay each propositional proof in Lean (requires --output)")
    args = parser.parse_args()
    if args.lean and not args.output:
        parser.error("--lean requires --output")
    if args.output:
        args.output.mkdir(parents=True, exist_ok=True)
    base = cnf.matrix_constraints(matrix())
    for kind in ("facet", "subfaces", "placement"):
        formula = placement(base) if kind == "placement" else cnf.query(None, kind, base)
        cnf.check_query(kind, formula, args.solver, args.output, args.lean)


if __name__ == "__main__":
    main()
