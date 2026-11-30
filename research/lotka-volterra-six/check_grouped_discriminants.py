"""Regenerate the compatible boundary cycles and replay their principal-minor certificates."""
import argparse
import csv
from fractions import Fraction
from functools import reduce
from itertools import permutations
from operator import or_
from pathlib import Path
import subprocess
import tempfile

from anchored_graph import canonical_masks
from check_endpoint_growth import bits, containing_component
from check_scoped_portfolios import pattern_from_masks
from polynomial_discriminants import all_principal
from principal_signs import PrincipalSigns
from row_dual import parse_scope_field
from witness_faces import block, determinant, equilibrium


HERE = Path(__file__).resolve().parent


def require(condition, message):
    if not condition:
        raise ValueError(message)


def negative_coefficient_control():
    """A sign-changing mass coefficient on a feasible six-vertex itinerary."""
    matrix = [
        [1, 0, 0, 0, 0, -1],
        [0, 1, 0, 0, 1, 0],
        [0, 0, 1, 1, 0, -1],
        [0, 0, -8, 1, 1, 0],
        [0, -8, 0, -8, 1, 0],
        [8, Fraction(-1, 2), 4, 0, 0, 1],
    ]
    a = [[-Fraction(v) for v in row] for row in matrix]
    z = [5, 13, 5, 21, 47, 6]
    r = [sum(m*x for m, x in zip(row, z)) for row in matrix]
    cycle = (22, 30, 60, 41, 43, 51)
    growth = {}
    response = {}
    for s in cycle:
        resident = tuple(bits(s))
        x, g = equilibrium(a, r, resident)
        require(all(x[j] > 0 for j in resident), "Infeasible control vertex")
        growth[s] = g
        den = determinant(block(matrix, resident))
        columns = [equilibrium(a, [row[j] for row in matrix], resident)[1] for j in range(6)]
        response[s] = [[den*columns[j][i] for j in range(6)] for i in range(6)]
    for s, t in zip(cycle, (*cycle[1:], cycle[0])):
        require(all(growth[s][j] > 0 for j in bits(t & ~s)), "Control entry sign")
        require(all(growth[t][j] < 0 for j in bits(s & ~t)), "Control exit sign")
    # Multilinearity in the six rows isolates one mass coefficient directly.
    choices = sorted(set(permutations((22, 22, 41, 41, 51, 60))))
    value = sum(determinant([response[s][i] for i, s in enumerate(choice)]) for choice in choices)
    require(value == -15878184246, "Signed mass coefficient changed")
    return value


def read_roster():
    with (HERE / "grouped-discriminants.tsv").open(encoding="ascii") as stream:
        keys = [(int(r["support_hex"], 16), int(r["negative_hex"], 16))
                for r in csv.DictReader(stream, delimiter="\t")]
    with (HERE / "grouped-discriminant-proofs.tsv").open(encoding="ascii") as stream:
        proofs = {}
        for row in csv.DictReader(stream, delimiter="\t"):
            key = int(row["support_hex"], 16), int(row["negative_hex"], 16)
            require(key not in proofs, "Duplicate proof class")
            components = [tuple(map(int, group.split(","))) for group in row["components"].split(";")]
            require(len(components) == len(set(components)), "Duplicate component")
            proofs[key] = set(components)
    require(keys and keys == sorted(set(keys)) == sorted(proofs), "Canonical proof tables disagree")
    return proofs


def verify(key, field, expected):
    pattern = pattern_from_masks(*key)
    require(canonical_masks(pattern.split("/")) == key, "Noncanonical sign matrix")
    require(field and field != "LIMIT", "Incomplete enumeration")
    signs = PrincipalSigns(pattern)
    records = []
    for scope, high, low in parse_scope_field(field):
        propagated = signs.propagate(high, low)
        if propagated is None:
            continue
        require(scope and all(s in range(1,63) for s in bits(scope))
                and reduce(or_, bits(scope)) == 63, "Surviving proper-facet cycle")
        records.append((scope, *map(tuple, propagated)))
    actual = {tuple(sorted(containing_component(r, records))) for r in records}
    require(actual == expected, "Regenerated components differ from the certificate")
    totals = [0, 0, 0]
    for supports in sorted(actual):
        passed, counts = all_principal(pattern, supports)
        require(passed, f"Failed polynomial certificate for {key}, {supports}: {counts}")
        totals[0] += counts[0]
        totals[1] += counts[1]
        totals[2] += (1 << len(supports)) - 1
    return len(records), totals


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scope-command", nargs="+", required=True)
    args = parser.parse_args()
    signed = negative_coefficient_control()
    with (HERE / "new-obstructions-fast.tsv").open(encoding="ascii") as stream:
        pattern = next(r["pattern"] for r in csv.DictReader(stream, delimiter="\t") if r["name"] == "T1")
    require(not all_principal(pattern, (57, 58, 60))[0], "Attracting-cycle control passed")
    proofs = read_roster()
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "classes.tsv"
        path.write_text("".join(f"{g:x}\t{h:x}\n" for g,h in proofs), encoding="ascii")
        result = subprocess.run([*args.scope_command, "portfolio-closure", str(path), "1", "5000000"],
                                capture_output=True, text=True, check=True)
    rows = list(csv.DictReader(result.stdout.splitlines(), delimiter="\t"))
    require([(int(r["support_hex"],16), int(r["negative_hex"],16)) for r in rows] == list(proofs),
            "Scanner returned different class keys")
    totals = [0,0,0]
    roots = 0
    for (key, expected), row in zip(proofs.items(), rows):
        count, stats = verify(key, row["cycle_support_masks"], expected)
        roots += count
        totals = [x+y for x,y in zip(totals,stats)]
    print(f"Verified {len(proofs)} classes, {roots} rooted cycles, {totals[0]} direct and "
          f"{totals[1]} grouped principal-minor proofs, {totals[2]} positive-mass strata, "
          f"signed coefficient {signed} and the attracting-cycle control.")


if __name__ == "__main__":
    main()
