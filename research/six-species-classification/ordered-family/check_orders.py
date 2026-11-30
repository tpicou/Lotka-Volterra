"""Replay the proper-facet and occupied-face checks for the two optional losses."""
import argparse
from itertools import combinations
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "averaged-family"))
import check_orders as shared

cnf = shared.cnf
BASE = ("-0-000", "0-0+0-", "00-00+", "000-+0", "+00---", "0+-0+-")


def comparisons():
    formula = shared.comparison_orders()
    for s, t in combinations(cnf.FACES, 2):
        for i, row in enumerate(BASE):
            for option in range(4 if i == 0 else 1):
                guards = [(9001 + b) * (-1 if option >> b & 1 else 1)
                          for b in range(2)] if i == 0 else []
                terms = [(shared.bigger(True, i, t, s), shared.bigger(True, i, s, t))]
                for j, sign in enumerate(row):
                    if i == 0 and j in (4, 5) and option >> (j - 4) & 1:
                        sign = "-"
                    up, down = shared.bigger(False, j, s, t), shared.bigger(False, j, t, s)
                    terms.append((up, down) if sign == "+" else
                                 (down, up) if sign == "-" else (shared.FALSE, shared.FALSE))
                for reverse in (False, True):
                    for trigger, term in enumerate(terms):
                        shared.insert(formula, shared.witness(28, i, s, t, option, reverse, trigger),
                                      *guards, -term[reverse], *(v[not reverse] for v in terms))
    return formula


def placement(common):
    f = cnf.Formula(common)
    cnf.weak_graph(f, True)
    cnf.compensated(f, lambda _: [])
    for s in cnf.BOUNDARY:
        f.add_clause(("chosenValid", s), -cnf.chosen(s), cnf.active(s))
    for n, row in enumerate(json.loads((HERE / "selections.json").read_text())):
        mismatch = [(-1 if s in row["faces"] else 1) * cnf.chosen(s) for s in cnf.BOUNDARY]
        mismatch.extend((-1 if gain else 1) * cnf.atom(s, i, 1) for s, i, gain in row["rates"])
        f.add_clause(shared.witness(30, n), *mismatch)
    return f


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solver", default="cadical")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    shared_orders = comparisons()
    common = cnf.common_constraints()
    for kind, formula in [("facet", cnf.query(None, "facet", common)), ("placement", placement(common))]:
        shared.replay(kind, shared_orders, formula, args.solver, args.output)


if __name__ == "__main__":
    main()

