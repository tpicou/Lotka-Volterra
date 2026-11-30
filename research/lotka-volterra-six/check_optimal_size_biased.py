"""Regenerate all rooted components and replay their optimal size-biased moment formulas."""
import argparse
import csv
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from functools import reduce
import json
from operator import or_
from pathlib import Path
import subprocess
import tempfile

from anchored_graph import canonical_masks
from check_endpoint_growth import bits, containing_component
from check_scoped_portfolios import pattern_from_masks
from check_size_biased import verified
from optimal_size_biased import optimal_size_biased_query
from principal_signs import PrincipalSigns
from row_dual import parse_scope_field
from witness_faces import equilibrium

HERE = Path(__file__).resolve().parent


def controls(z3, seconds):
    data = json.loads((HERE / "witnesses-pruned.json").read_text(encoding="utf-8"))
    row = next(r for r in data if r["sample"] == "N1")
    a = [list(map(Fraction, line)) for line in row["A"]]
    rates = list(map(Fraction, row["r"]))
    pattern = "/".join("".join("+" if x > 0 else "-" if x < 0 else "0" for x in line) for line in a)
    vertices = tuple(row["cycle"])
    high, low = [0] * 6, [0] * 6
    for s in range(63):
        growth = equilibrium(a, rates, bits(s))[1]
        for i in range(6):
            if not s >> i & 1:
                (high if growth[i] > 0 else low)[i] |= 1 << s
    scope = sum(1 << s for s in vertices)
    verified(optimal_size_biased_query(pattern, vertices, (scope, high, low)), z3, seconds, "sat")
    diagonal = "/".join("".join("-" if i == j else "0" for j in range(6)) for i in range(6))
    verified(optimal_size_biased_query(diagonal, (1, 2), (6, [0]*6, [0]*6)), z3, seconds)


def jobs(key, field):
    pattern = pattern_from_masks(*key)
    if canonical_masks(pattern.split("/")) != key or not field or field == "LIMIT":
        raise ValueError("Expected a canonical pattern and a complete list of roots")
    sign_solver = PrincipalSigns(pattern)
    records = []
    for scope, high, low in parse_scope_field(field):
        propagated = sign_solver.propagate(high, low)
        if propagated is None:
            continue
        nodes = bits(scope)
        if not nodes or any(s not in range(1, 63) for s in nodes) or reduce(or_, nodes) != 63:
            raise ValueError("Invalid or proper-carrier rooted cycle")
        records.append((scope, *map(tuple, propagated)))
    if not records:
        raise ValueError("Expected at least one surviving root")
    return [(pattern, containing_component(root, records), root) for root in records]


def check(job):
    (pattern, vertices, root), z3, seconds = job
    verified(optimal_size_biased_query(pattern, vertices, root), z3, seconds)
    return 2 ** len(vertices) - 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scope-command", required=True, nargs="+")
    parser.add_argument("--z3", required=True)
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--seconds", type=int, default=90)
    args = parser.parse_args()
    controls(args.z3, args.seconds)
    with (HERE / "optimal-size-biased.tsv").open(encoding="ascii") as stream:
        rows = csv.DictReader(stream, delimiter="\t")
        if rows.fieldnames != ["support_hex", "negative_hex"]:
            raise ValueError("Unexpected canonical lookup columns")
        keys = [(int(r["support_hex"], 16), int(r["negative_hex"], 16)) for r in rows]
    if not keys or keys != sorted(set(keys)):
        raise ValueError("Expected distinct canonical graph keys")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "keys.tsv"
        path.write_text("".join(f"{a:x}\t{b:x}\n" for a,b in keys), encoding="ascii")
        output = subprocess.check_output([*args.scope_command, "portfolio-closure", str(path),
                                          str(args.workers), "120000"], text=True)
    rows = list(csv.DictReader(output.splitlines(), delimiter="\t"))
    if [(int(r["support_hex"], 16), int(r["negative_hex"], 16)) for r in rows] != keys:
        raise ValueError("Unexpected enumerated graph keys")
    queries = [job for key, row in zip(keys, rows) for job in jobs(key, row["cycle_support_masks"])]
    with ProcessPoolExecutor(args.workers) as pool:
        counts = list(pool.map(check, [(job, args.z3, args.seconds) for job in queries]))
    noun = "class" if len(keys) == 1 else "classes"
    print(f"Verified {len(keys)} optimal size-biased {noun}, {len(queries)} two-solver root exclusions, "
          f"{sum(counts)} potential nonempty active-support subsets and both controls.")


if __name__ == "__main__":
    main()
