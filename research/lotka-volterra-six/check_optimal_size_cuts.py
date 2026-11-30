"""Certify fixed-support exclusions before applying them to a grouped optimal-moment query."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import csv
from functools import reduce
import json
from operator import or_
from pathlib import Path
import subprocess
import tempfile

from anchored_graph import canonical_masks
from check_endpoint_growth import bits, containing_component
from check_optimal_size_biased import controls
from check_ordered_mixtures import FastRules
from check_scoped_portfolios import pattern_from_masks
from check_size_biased import verified
from optimal_charts import chart_query
from optimal_size_biased import optimal_size_biased_query
from ordered_mixtures import any_of, ordered_query, term
from row_dual import parse_scope_field


HERE = Path(__file__).resolve().parent


def require(test, message):
    if not test:
        raise ValueError(message)


def grouped_query(pattern, vertices, root, cuts):
    initial = optimal_size_biased_query(pattern, vertices, root)
    prefix, split, tail = initial.partition("(check-sat)")
    require(split and not tail.strip(), "Expected one terminal solver call")
    lines = [prefix]
    for active, _ in cuts:
        other_mask = any_of(
            term("not", f"active{s}") if s in active else f"active{s}" for s in vertices
        )
        lines.append(term("assert", other_mask))
    # Growth columns on the positive-price hyperplane have affine dimension at most five.
    count = term("+", *(term("ite", f"active{s}", "1", "0") for s in vertices))
    lines.append(term("assert", term("<=", count, "6")))
    return "\n".join([*lines, "(check-sat)", ""])


def obligations(key, field, certificate):
    pattern = pattern_from_masks(*key)
    require(canonical_masks(pattern.split("/")) == key and field and field != "LIMIT",
            "Noncanonical key or incomplete enumeration")
    fast = FastRules(pattern)
    removed = certificate["excluded_roots"]
    require(removed == sorted(set(removed)) and all(type(j) is int and j >= 0 for j in removed),
            "Malformed feasibility exclusions")
    records, checked_removals = {}, set()
    for j, (scope, high, low) in enumerate(parse_scope_field(field)):
        inferred = fast.signs.propagate(high, low)
        if inferred is None:
            continue
        root = (scope, *map(tuple, inferred))
        nodes = tuple(bits(scope))
        require(nodes and all(s in range(1, 63) for s in nodes), "Invalid root supports")
        if j in removed:
            checked_removals.add(j)
            query = ordered_query(pattern, nodes, root, extra=True, feasibility_only=True)
            yield ("root feasibility", j, (), query)
        else:
            require(reduce(or_, nodes) == 63, "Unexcluded proper-carrier cycle")
            records[j] = root
    require(checked_removals == set(removed), "An indicated raw root was missing or redundant")
    roots = certificate["roots"]
    indices = [branch["index"] for branch in roots]
    require(all(type(i) is int for i in indices) and indices == sorted(records) and records,
            "Duplicate, missing, extraneous or unordered root")
    for branch in roots:
        index = branch["index"]
        root = records[index]
        vertices = tuple(containing_component(root, records.values()))
        cuts, seen = [], set()
        for item in branch["cuts"]:
            active = tuple(item["supports"])
            mode = item["method"]
            require(
                active and all(type(s) is int for s in active) and active == tuple(sorted(set(active)))
                and set(active) <= set(vertices) and active not in seen,
                "Invalid or repeated selector cut"
            )
            seen.add(active)
            if mode == "cardinality":
                require(len(active) > 6, "The cardinality cut is not justified")
                yield ("cardinality", index, active, None)
            else:
                require(mode in ("columns", "principal") and len(active) <= 6,
                        "Unknown fixed-support claim")
                inferred = fast.active_record(active, root)
                require(inferred is not None, "Listed chart has contradictory resident signs")
                query = chart_query(pattern, active, inferred, principal=mode == "principal")
                yield (mode, index, active, query)
            cuts.append((active, mode))
        yield ("grouped", index, (), grouped_query(pattern, vertices, root, cuts))


def check(job):
    key, tag, index, vertices, query, executable, seconds = job
    try:
        verified(query, executable, seconds)
    except Exception as exc:
        raise ValueError(f"{key[0]:x}:{key[1]:x}, {tag}, root {index}, supports {vertices}") from exc
    return tag


def read_proofs():
    proofs = {}
    with (HERE / "optimal-size-cuts.tsv").open(encoding="ascii") as stream:
        reader = csv.DictReader(stream, delimiter="\t")
        require(reader.fieldnames == ["support_hex", "negative_hex"], "Unexpected lookup columns")
        keys = [(int(r["support_hex"], 16), int(r["negative_hex"], 16)) for r in reader]
    with (HERE / "optimal-size-cut-proofs.jsonl").open(encoding="ascii") as stream:
        for line in stream:
            record = json.loads(line)
            key = int(record["support_hex"], 16), int(record["negative_hex"], 16)
            require(key not in proofs, "Duplicate proof record")
            proofs[key] = record
    require(keys and keys == list(proofs) == sorted(set(keys)), "Canonical proof roster disagreement")
    return proofs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scope-command", nargs="+", required=True)
    parser.add_argument("--z3", required=True)
    parser.add_argument("--seconds", type=int, default=90)
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    controls(args.z3, args.seconds)
    proofs = read_proofs()
    with tempfile.TemporaryDirectory() as directory:
        source = Path(directory) / "cases.tsv"
        source.write_text("".join(f"{a:x}\t{b:x}\n" for a, b in proofs), encoding="ascii")
        command = [*args.scope_command, "portfolio-closure", str(source), str(args.workers), "5000000"]
        run = subprocess.run(command, check=True, text=True, capture_output=True)
    rows = list(csv.DictReader(run.stdout.splitlines(), delimiter="\t"))
    require([(int(r["support_hex"], 16), int(r["negative_hex"], 16)) for r in rows] == list(proofs),
            "Scanner roster disagreement")
    jobs, counts = [], Counter()
    for key, row in zip(proofs, rows):
        for tag, idx, active, query in obligations(key, row["cycle_support_masks"], proofs[key]):
            if query is None:
                counts[tag] += 1
            else:
                jobs.append((key, tag, idx, active, query, args.z3, args.seconds))
    # Every independent SMT obligation must pass. A grouped verdict counts only
    # when every individual stratum used to obtain it is also certified.
    with ProcessPoolExecutor(args.workers) as pool:
        counts.update(pool.map(check, jobs))
    print(f"Verified {len(proofs)} cases, {counts['root feasibility']} feasibility exclusions, "
          f"{counts['columns']} column and {counts['principal']} principal-chart cuts, "
          f"{counts['cardinality']} listed cardinality cuts, and {counts['grouped']} grouped root queries "
          "in Z3 and cvc5, including both controls.")


if __name__ == "__main__":
    main()
