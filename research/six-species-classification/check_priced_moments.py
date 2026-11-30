"""Replay the conditional-price certificates after regenerating all root cycles from the graph."""
import argparse
import csv
import hashlib
import json
import subprocess
import tempfile
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from functools import reduce
from operator import or_
from pathlib import Path

from anchored_graph import canonical_masks
from check_endpoint_growth import bits, containing_component
from check_ordered_mixtures import FastRules
from check_scoped_portfolios import pattern_from_masks
from check_invasion import cvc5_answer, z3_answer
from check_size_biased import verified
from optimal_charts import chart_query
from ordered_mixtures import ordered_query
from priced_moments import fixed_query, grouped_query
from row_dual import parse_scope_field
from size_biased import size_biased_query
from witness_faces import equilibrium


HERE = Path(__file__).resolve().parent


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def read_data():
    with (HERE / "priced-moments.tsv").open(encoding="ascii") as stream:
        rows = csv.DictReader(stream, delimiter="\t")
        require(rows.fieldnames == ["support_hex", "negative_hex"], "Incorrect table headers")
        keys = [(int(r["support_hex"], 16), int(r["negative_hex"], 16)) for r in rows]
    require(keys and keys == sorted(set(keys)), "Expected distinct canonical keys in order")
    with (HERE / "priced-moment-proofs.jsonl").open(encoding="ascii") as stream:
        manifests = [json.loads(line) for line in stream]
    require([(int(r["support_hex"], 16), int(r["negative_hex"], 16)) for r in manifests] == keys,
            "Manifest and certificate table differ")
    return keys, manifests


def obligations(key, field, manifest):
    pattern = pattern_from_masks(*key)
    require(canonical_masks(pattern.split("/")) == key and field and field != "LIMIT",
            "Expected canonical masks and a complete cycle enumeration")
    fast = FastRules(pattern)
    removed = manifest["excluded_roots"]
    require(all(type(i) is int and i >= 0 for i in removed) and removed == sorted(set(removed)),
            "Malformed omitted roots")
    checked = set()
    roots = {}
    for index, (scope, high, low) in enumerate(parse_scope_field(field)):
        inferred = fast.signs.propagate(high, low)
        if inferred is None:
            continue
        root = (scope, *map(tuple, inferred))
        nodes = tuple(bits(scope))
        require(nodes and all(1 <= s < 63 for s in nodes), "Invalid rooted support")
        if index in removed:
            checked.add(index)
            yield "feasibility", index, (), ordered_query(pattern, nodes, root, True, feasibility_only=True)
        else:
            require(reduce(or_, nodes) == 63, "Unexcluded proper-carrier cycle")
            roots[index] = root
    require(checked == set(removed), "Unused omitted root")
    branches = manifest["roots"]
    require(roots and [b["index"] for b in branches] == sorted(roots)
            and all(type(b["index"]) is int for b in branches), "Missing or repeated rooted branch")
    for branch in branches:
        index = branch["index"]
        root = roots[index]
        vertices = tuple(containing_component(root, roots.values()))
        cuts = []
        for cut in branch["cuts"]:
            active = tuple(cut["supports"])
            method = cut["method"]
            require(active and len(active) <= 6 and all(type(i) is int for i in active)
                    and active == tuple(sorted(set(active))) and set(active) <= set(vertices)
                    and active not in cuts, "Invalid or duplicated fixed-support exclusion")
            if method == "fast":
                require(fast.excludes(active, root), "Invalid combinatorial exclusion")
                query = None
            else:
                inferred = fast.active_record(active, root)
                require(inferred is not None, "Redundant exclusion on contradictory signs")
                if method in ("columns", "moments", "ratios", "midpoints"):
                    query = fixed_query(pattern, active, inferred, columns=method != "moments",
                                        ratios=method in ("ratios", "midpoints"), midpoints=method == "midpoints")
                elif method == "size":
                    query = size_biased_query(pattern, active, inferred)
                elif method in ("chart", "principal"):
                    query = chart_query(pattern, active, inferred, principal=method == "principal")
                else:
                    raise ValueError(f"Unknown method {method}")
            cuts.append(active)
            yield method, index, active, query
        yield "grouped", index, (), grouped_query(pattern, vertices, root, cuts)


def control_queries():
    data = json.loads((HERE / "witnesses-pruned.json").read_text(encoding="utf-8"))
    control = next(row for row in data if row["sample"] == "N1")
    a = [list(map(Fraction, row)) for row in control["A"]]
    rates = list(map(Fraction, control["r"]))
    p = "/".join("".join("+" if v > 0 else "-" if v < 0 else "0" for v in row) for row in a)
    vertices = tuple(control["cycle"])
    high, low = [0]*6, [0]*6
    for s in range(63):
        growth = equilibrium(a, rates, bits(s))[1]
        for i in range(6):
            if not s >> i & 1:
                (high if growth[i] > 0 else low)[i] |= 1 << s
    root = (sum(1 << s for s in vertices), high, low)
    diagonal = "/".join("".join("-" if i == j else "0" for j in range(6)) for i in range(6))
    yield grouped_query(p, vertices, root), "sat"
    yield fixed_query(p, vertices, root), "sat"
    yield grouped_query(diagonal, (1, 2), (6, [0]*6, [0]*6)), "unsat"


def assertion_subset(query, receipt):
    require(hashlib.sha256(query.encode("utf-8")).hexdigest() == receipt["sha256"],
            "The solver formula differs from the archived assertion selection")
    declarations, assertions = [], []
    for line in query.splitlines():
        if line.startswith("(assert "):
            assertions.append(line)
        elif line and line != "(check-sat)":
            require(line.startswith(("(set-logic ", "(declare-const ", "(define-fun ")),
                    "Unexpected command while selecting a subset of assertions")
            declarations.append(line)
    indices = receipt["indices"]
    require(indices and all(type(i) is int and 0 <= i < len(assertions) for i in indices)
            and indices == sorted(set(indices)), "Invalid assertion indices")
    return "\n".join([*declarations, *(assertions[i] for i in indices), "(check-sat)", ""])


def check(job):
    key, method, index, supports, query, receipt, z3, seconds = job
    if query is not None:
        try:
            if receipt is None:
                verified(query, z3, seconds)
            else:
                subset = assertion_subset(query, receipt)
                require(z3_answer(z3, query, seconds) == "unsat", "Original query admitted by Z3")
                require(cvc5_answer(subset, seconds) == "unsat", "Assertion subset admitted by cvc5")
        except ValueError as exc:
            raise ValueError(f"Failed {method} at {key[0]:x}:{key[1]:x}/{index}/{supports}") from exc
    return method


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scope-command", nargs="+", required=True)
    parser.add_argument("--z3", required=True)
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--seconds", type=int, default=90)
    args = parser.parse_args()
    for query, expected in control_queries():
        verified(query, args.z3, args.seconds, expected)
    keys, manifests = read_data()
    receipts = {}
    with (HERE / "priced-moment-assertions.jsonl").open(encoding="ascii") as stream:
        for line in stream:
            row = json.loads(line)
            tag = (int(row["support_hex"], 16), int(row["negative_hex"], 16),
                   row["root"], row["method"], tuple(row["supports"]))
            require(tag not in receipts, "Duplicate assertion selection")
            receipts[tag] = row
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "keys.tsv"
        path.write_text("".join(f"{a:x}\t{b:x}\n" for a,b in keys), encoding="ascii")
        result = subprocess.check_output([*args.scope_command, "portfolio-closure", str(path),
                                          str(args.workers), "5000000"], text=True)
    rows = list(csv.DictReader(result.splitlines(), delimiter="\t"))
    require([(int(r["support_hex"], 16), int(r["negative_hex"], 16)) for r in rows] == keys,
            "Scope scanner returned incomplete or mismatched keys")
    jobs = []
    for key, record, row in zip(keys, manifests, rows):
        for method, index, active, query in obligations(key, row["cycle_support_masks"], record):
            receipt = receipts.pop((*key, index, method, active), None)
            require(query is not None or receipt is None, "Unused assertion selection")
            jobs.append((key, method, index, active, query, receipt, args.z3, args.seconds))
    require(not receipts, "Extraneous assertion selection")
    with ProcessPoolExecutor(args.workers) as pool:
        counts = Counter(pool.map(check, jobs))
    print(f"Verified {len(keys)} pattern(s), {dict(sorted(counts.items()))}, and all three controls.")

if __name__ == "__main__":
    main()

