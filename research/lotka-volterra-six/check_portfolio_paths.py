"""Check the ten-arc cycle lists and exact sixteen-arc permanence controls."""
import argparse
import csv
import json
from fractions import Fraction
from functools import lru_cache, reduce
from itertools import combinations
from operator import or_
from pathlib import Path

from check_invasion import cvc5_answer, z3_answer
from invasion_query import setup
from itinerary_pivots import pivot_query
from witness_faces import determinant, equilibrium, require


HERE = Path(__file__).resolve().parent


def literals(path, full):
    positive = {(s ^ (1 << i), i) for s in [full, *path]
                for i in range(full.bit_length()) if s >> i & 1}
    nonpositive = set()
    for s, t in zip(path, path[1:] + path[:1]):
        for i in range(full.bit_length()):
            if (t & ~s) >> i & 1:
                positive.add((s, i))
            if (s & ~t) >> i & 1:
                nonpositive.add((t, i))
    return positive, nonpositive


def check_lists(records):
    for record in records:
        n = len(record["pattern"].split("/"))
        full = (1 << n) - 1
        paths = record["paths"]
        require(len({tuple(p) for p in paths}) == len(paths), "Repeated itinerary")
        for path in paths:
            require(len(set(path)) == len(path) and min(path) == path[0]
                    and all(0 < s < full for s in path), "Invalid elementary cycle")
            require(reduce(or_, path) == full, "A proper face contains a listed cycle")
        for a, b in combinations(paths, 2):
            ap, an = literals(a, full)
            bp, bn = literals(b, full)
            require(bool(ap & bn or an & bp), "Two itineraries lack a conflicting sign")


def check_controls(records):
    required = {(row["id"], i): (row["pattern"], path) for row in records
                for i, path in enumerate(row["paths"])}
    with (HERE / "portfolio-ten-controls.tsv").open() as source:
        for control in csv.DictReader(source, delimiter="\t"):
            key = (control["id"], int(control["path_index"]))
            require(key in required, "Missing or repeated control identifier")
            pattern, path = required.pop(key)
            entries, count = setup(pattern)
            gains = list(map(Fraction, control["gains"].split(",")))
            interior = list(map(Fraction, control["interior_equilibrium"].split(",")))
            n = len(entries)
            require(len(gains) == count and len(interior) == n
                    and min(gains + interior) > 0, "Invalid positive parameters")
            matrix = [[-sign * (gains[mask.bit_length()-1] if mask else Fraction(1))
                       for sign, mask in row] for row in entries]
            r = [-sum(a * v for a, v in zip(row, interior)) for row in matrix]
            actual, _ = equilibrium(matrix, r, list(range(n)))
            require(actual == interior, "Interior equilibrium mismatch")
            for prev, support, nxt in zip(path[-1:] + path[:-1], path, path[1:] + path[:1]):
                resident = [i for i in range(n) if support >> i & 1]
                x, rate = equilibrium(matrix, r, resident)
                require(all(x[i] > 0 for i in resident), "Infeasible resident face")
                require(all(rate[i] > 0 for i in range(n) if (nxt & ~support) >> i & 1),
                        "Gained species fails to invade")
                require(all(rate[i] < 0 for i in range(n) if (prev & ~support) >> i & 1),
                        "Lost species lacks strict negative growth")
    require(not required, "A listed cycle lacks a rational realization")


def check_dense_realization(pattern, record):
    setup(pattern)  # Checks strong connectivity, signs and the cycle hypothesis.
    rows = pattern.split("/")
    require(len(rows) == 6 and sum(v != "0" for v in "".join(rows)) == 22,
            "Expected six species and sixteen off-diagonal interactions")
    matrix = [list(map(Fraction, row)) for row in record["A"]]
    actual = ["".join("+" if a > 0 else "-" if a < 0 else "0" for a in row) for row in matrix]
    require(actual == rows, "Control coefficients differ from the signed pattern")
    z, weights = [list(map(Fraction, record[k])) for k in ("interior", "weights")]
    require(len(z) == len(weights) == 6 and min(z + weights) > 0, "Control positivity")
    r = [-sum(a*x for a, x in zip(row, z)) for row in matrix]
    rates = {}
    for s in range(63):
        residents = [i for i in range(6) if s >> i & 1]
        y, growth = equilibrium(matrix, r, residents)
        if all(y[i] > 0 for i in residents):
            rates[s] = growth
            require(sum(a*b for a, b in zip(weights, growth)) > 0,
                    f"Nonpositive weighted boundary growth on support {s}")
    require(len(rates) == record["feasible_proper"], "Feasible support count")
    cycle = record["cycle"]
    require(len(cycle) >= 3 and len(set(cycle)) == len(cycle) and
            all(s in rates for s in cycle), "Invalid dense control itinerary")
    for s, t in zip(cycle, cycle[1:] + cycle[:1]):
        require((s | t) != 63 and t & ~s, "Invalid boundary transition")
        require(all(rates[s][i] > 0 for i in range(6) if (t & ~s) >> i & 1),
                "The control lacks a strict gain")
        require(all(rates[t][i] < 0 for i in range(6) if (s & ~t) >> i & 1),
                "The control lacks a strict loss")
    return r, rates


def check_dense_controls():
    records = json.loads((HERE / "sixteen-cycle-controls.json").read_text(encoding="ascii"))
    require(len({r["pattern"] for r in records}) == len(records) == 5, "Dense control count")
    diagnostics = 0
    for record in records:
        pattern = record["pattern"]
        check_dense_realization(pattern, record)
        if "mixture_control" in record:
            diagnostic = record["mixture_control"]
            r, rates = check_dense_realization(pattern, diagnostic)
            check_mixture_control(r, rates, diagnostic)
            diagnostics += 1
    require(diagnostics == 1, "Expected one five-support diagnostic")


def check_mixture_control(r, rates, control):
    require(sum(1 << i for i, value in enumerate(r) if value > 0) == 13,
            "Incorrect positive intrinsic-growth mask")
    faces = tuple(control["active"])
    require(faces == (14, 19, 22, 44, 57) and set(faces) <= set(control["cycle"]),
            "Incorrect five-support mixture")
    a, b = rates[19][2], -rates[19][3]
    u, v = -rates[22][0], rates[22][3]
    w, x = rates[44][0], -rates[44][1]
    require(min(a, v, w, rates[14][0], rates[57][1]) > 0 and min(b, u, x, -rates[57][2]) >= 0,
            "Mixture growth signs differ from the specified branch")
    output = v*w*a*rates[57][1] + b*u*x*rates[57][2]
    require(output > 0, "Expected a strict product inequality at the diagnostic realization")

    @lru_cache(None)
    def minor(species, columns):
        return determinant([[rates[s][i] for s in columns] for i in species])

    counts = []
    for order in range(1, len(faces)+1):
        count = 0
        for species in combinations(range(6), order):
            for columns in combinations(faces, order-1):
                cofactors = [(-1)**(i+order-1) * minor(species[:i]+species[i+1:], columns)
                             for i in range(order)]
                for orientation in (-1, 1):
                    p = [orientation*t for t in cofactors]
                    if min(p) < 0:
                        continue
                    dots = [sum(weight*rates[s][i] for i, weight in zip(species, p))
                            for s in faces]
                    count += min(dots) >= 0 and max(dots) > 0
        counts.append(count)
    require(counts == [0, 0, 0, 4, 10], "Incorrect cofactor counts by order")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--z3", default="z3", help="Z3 executable")
    parser.add_argument("--seconds", type=int, default=120)
    parser.add_argument("--controls-only", action="store_true")
    args = parser.parse_args()
    records = json.loads((HERE / "portfolio-ten.json").read_text())
    check_lists(records)
    check_controls(records)
    print("Verified exact strict-gain and strict-loss realizations for all listed paths.")
    check_dense_controls()
    print("Verified six sixteen-arc realizations on five patterns, including the cofactor counts on the five-support mixture.")
    if args.controls_only:
        return
    for record in records:
        query = pivot_query(record["pattern"], degree=1, prune=True, exclude_paths=record["paths"])
        for solver, answer in [("Z3", z3_answer(args.z3, query, args.seconds)),
                               ("cvc5", cvc5_answer(query, args.seconds))]:
            require(answer == "unsat", f"{record['id']} alternate-cycle query in {solver}: {answer}")
        print(record["id"], "all other elementary cycles excluded by both solvers.")


if __name__ == "__main__":
    main()
