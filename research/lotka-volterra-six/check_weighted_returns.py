"""Replay a return-edge exclusion on every active mixture and every rooted cycle."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import csv
from functools import reduce
from itertools import combinations
from operator import or_
from pathlib import Path
import subprocess
import tempfile

from anchored_graph import canonical_masks
from check_endpoint_growth import bits, candidate_edges, containing_component, has_spanning_cycle
from check_invasion import cvc5_answer, z3_answer
from check_ordered_mixtures import FastRules
from check_scoped_portfolios import pattern_from_masks
from comparison_growth import ComparisonGrowth
from principal_signs import PrincipalSigns
from row_dual import parse_scope_field
from weighted_returns import weighted_return_query

HERE = Path(__file__).resolve().parent


def verify(job):
    graph, negative, branches, field, executable, seconds = job
    pattern = pattern_from_masks(graph, negative)
    if canonical_masks(pattern.split("/")) != (graph, negative) or not field or field == "LIMIT":
        raise ValueError("Noncanonical pattern or incomplete itinerary enumeration")
    signs = PrincipalSigns(pattern)
    live = {}
    for index, (scope, high, low) in enumerate(parse_scope_field(field)):
        inferred = signs.propagate(high, low)
        if inferred is None:
            continue
        if not scope or any(s not in range(1, 63) for s in bits(scope)) or reduce(or_, bits(scope)) != 63:
            raise ValueError("An unexcluded cycle lies in a proper facet")
        live[index] = (scope, *map(tuple, inferred))
    if not live or set(branches) != set(live):
        raise ValueError("Missing or extraneous root cycle")
    rules, comparison = FastRules(pattern), ComparisonGrowth(pattern)
    calls = 0
    for index, root in live.items():
        scope, high, low = root
        edges = candidate_edges(*root)
        blocked = branches[index]
        if not has_spanning_cycle(scope, edges) or not blocked <= {s | t for s, t in edges}:
            raise ValueError("Incorrect edge union or input cycle")
        if has_spanning_cycle(scope, {(s, t) for s, t in edges if s | t not in blocked}):
            raise ValueError("A cycle through every root vertex survives")
        vertices = containing_component(root, live.values())
        for size in range(1, len(vertices) + 1):
            for active in combinations(vertices, size):
                if rules.excludes(active, root):
                    continue
                for residents in sorted(blocked):
                    if comparison.excludes(active, residents, high, low):
                        continue
                    query = weighted_return_query(pattern, active, root, residents)
                    answers = z3_answer(executable, query, seconds), cvc5_answer(query, seconds)
                    if answers != ("unsat", "unsat"):
                        raise ValueError(f"Unconfirmed mixture {active} at {graph:x}:{negative:x}, "
                                         f"root {index}, residents {residents}: {answers}")
                    calls += 1
    return len(live), calls


def read_proofs(path):
    output = {}
    with path.open(encoding="ascii") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            key = int(row["support_hex"], 16), int(row["negative_hex"], 16)
            if key in output:
                raise ValueError("Duplicate class")
            branches = {}
            for field in row["blocked_unions"].split(";"):
                raw, values = field.split(":")
                index = int(raw)
                if index in branches:
                    raise ValueError("Duplicate root cycle")
                branches[index] = {int(value) for value in values.split(",")}
            output[key] = branches
    return output


def controls(executable, seconds):
    from fractions import Fraction
    import json
    from witness_faces import equilibrium
    row = next(r for r in json.loads((HERE / "witnesses-pruned.json").read_text()) if r["sample"] == "N1")
    a = [list(map(Fraction, x)) for x in row["A"]]
    r = list(map(Fraction, row["r"]))
    pattern = "/".join("".join("+" if z > 0 else "-" if z < 0 else "0" for z in line) for line in a)
    high, low = [0] * 6, [0] * 6
    for s in range(63):
        rates = equilibrium(a, r, bits(s))[1]
        for i in range(6):
            if not s >> i & 1:
                (high if rates[i] > 0 else low)[i] |= 1 << s
    active = tuple(row["cycle"])
    scope = sum(1 << s for s in active)
    diagonal = "/".join("".join("-" if i == j else "0" for j in range(6)) for i in range(6))
    queries = [(weighted_return_query(pattern, active, (scope, high, low), 61), "sat"),
               (weighted_return_query(diagonal, (1, 2), (6, [0]*6, [0]*6), 0), "unsat")]
    for query, expected in queries:
        if (z3_answer(executable, query, seconds), cvc5_answer(query, seconds)) != (expected, expected):
            raise ValueError("Weighted return positive or negative control failed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scope-command", nargs="+", required=True)
    parser.add_argument("--z3", required=True)
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--seconds", type=int, default=45)
    args = parser.parse_args()
    controls(args.z3, args.seconds)
    proofs = read_proofs(HERE / "weighted-return-proofs.tsv")
    with (HERE / "weighted-returns.tsv").open(encoding="ascii") as stream:
        keys = [(int(r["support_hex"], 16), int(r["negative_hex"], 16)) for r in csv.DictReader(stream, delimiter="\t")]
    if not keys or keys != sorted(proofs):
        raise ValueError("Proof manifest and canonical lookup disagree")
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "input.tsv"
        path.write_text("".join(f"{g:x}\t{n:x}\n" for g, n in keys), encoding="ascii")
        result = subprocess.run([*args.scope_command, "portfolio-closure", str(path), str(args.workers), "2000000"],
                                capture_output=True, text=True, check=True)
    rows = list(csv.DictReader(result.stdout.splitlines(), delimiter="\t"))
    if [(int(r["support_hex"], 16), int(r["negative_hex"], 16)) for r in rows] != keys:
        raise ValueError("Itinerary enumeration changed the selected class list")
    jobs = [(g, n, proofs[g, n], row["cycle_support_masks"], args.z3, args.seconds)
            for (g, n), row in zip(keys, rows)]
    with ProcessPoolExecutor(args.workers) as pool:
        records = list(pool.map(verify, jobs))
    print(f"Replayed {len(keys)} weighted-return classes, {sum(r for r, _ in records)} rooted cycles, "
          f"{sum(q for _, q in records)} two-solver exclusions and both controls.")


if __name__ == "__main__":
    main()
