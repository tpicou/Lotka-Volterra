"""Replay the joint finite checks for all four optional inputs of the distinct matrix."""
import argparse
from itertools import combinations, product
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "averaged-family"))
import check_orders as shared

cnf = shared.cnf
ROWS = ("-+000-", "0-00+0", "00-0++", "00--0-", "0--+-0", "+00+0-")
OPTIONAL = ((2, 1), (0, 4), (0, 3), (5, 1))


def comparisons():
    formula = shared.comparison_orders()
    for s, t in combinations(cnf.FACES, 2):
        for i, row in enumerate(ROWS):
            options = [(k, j) for k, (r, j) in enumerate(OPTIONAL) if r == i]
            for values in product((False, True), repeat=len(options)):
                switches = sum(int(on) << k for (k, _), on in zip(options, values))
                guards = [(-1 if on else 1) * (9001 + k)
                          for (k, _), on in zip(options, values)]
                entries = dict((j, "+" if on else "0") for (_, j), on in zip(options, values))
                terms = [(shared.bigger(True, i, t, s), shared.bigger(True, i, s, t))]
                for j in cnf.SPECIES:
                    sign = entries.get(j, row[j])
                    up = shared.bigger(False, j, s, t)
                    down = shared.bigger(False, j, t, s)
                    terms.append((up, down) if sign == "+" else
                                 (down, up) if sign == "-" else (shared.FALSE, shared.FALSE))
                for reverse in (False, True):
                    for k, term in enumerate(terms):
                        rule = shared.witness(28, i, s, t, switches, reverse, k)
                        shared.insert(formula, rule, *guards, -term[reverse],
                                      *(other[not reverse] for other in terms))
    return formula


def schema(kind):
    common = cnf.common_constraints()
    if kind != "placement":
        return cnf.query(None, kind, common)
    formula = cnf.Formula(common)
    cnf.weak_graph(formula, True)
    cnf.compensated(formula, lambda _: [])
    for s in cnf.BOUNDARY:
        formula.add_clause(("chosenValid", s), -cnf.chosen(s), cnf.active(s))
    rows = [([26, 28, 37, 44, *tail], [(26, 5), (28, 0), (tail[0], 2)])
            for tail in ((50,), (51,), (50, 51))]
    for faces in json.loads((HERE / "residuals.json").read_text()):
        gains = [(26, 5)] + [(s, i) for s, i in [(29, 1), (29, 5), (50, 2), (51, 2),
                                                (54, 0), (54, 3), (58, 0), (58, 2)] if s in faces]
        rows.append((faces, gains))
    for n, (faces, gains) in enumerate(rows):
        failure = [-cnf.chosen(s) if s in faces else cnf.chosen(s) for s in cnf.BOUNDARY]
        formula.add_clause(shared.witness(30, n), *failure, *(-cnf.atom(s, i, 1) for s, i in gains))
    return formula


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solver", default="cadical")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    orders = comparisons()
    for kind in ("facet", "placement"):
        shared.replay(kind, orders, schema(kind), args.solver, args.output)


if __name__ == "__main__":
    main()
