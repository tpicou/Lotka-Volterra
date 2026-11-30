"""Regenerate every rooted component and exclude saturated mixtures by size-biased means."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import csv
from fractions import Fraction
from functools import reduce
from itertools import combinations
import json
from operator import or_
from pathlib import Path
import subprocess
import tempfile

from anchored_graph import canonical_masks
from check_endpoint_growth import bits, containing_component
from check_invasion import cvc5_answer, z3_answer
from check_ordered_mixtures import FastRules
from check_scoped_portfolios import pattern_from_masks
from joint_size_biased import joint_size_biased_query
from ordered_mixtures import ordered_query
from principal_signs import PrincipalSigns
from row_dual import parse_scope_field
from size_biased import size_biased_query
from witness_faces import equilibrium

HERE = Path(__file__).resolve().parent


def verified(query, z3, seconds, expected="unsat"):
    answers = z3_answer(z3, query, seconds), cvc5_answer(query, seconds)
    if answers != (expected, expected):
        raise ValueError(f"Expected {expected} from both solvers, got {answers}")


def check(job):
    key, field, omitted, z3, seconds, *settings = job
    mode, blocked = settings if settings else ("strata", {})
    if mode not in ("strata","component") or (mode=="strata" and blocked):
        raise ValueError("Invalid grouped proof settings")
    pattern = pattern_from_masks(*key)
    if canonical_masks(pattern.split("/")) != key or not field or field == "LIMIT":
        raise ValueError("Expected a canonical pattern with complete closure enumeration")
    signs, rules = PrincipalSigns(pattern), FastRules(pattern)
    live = {}
    roots = parse_scope_field(field)
    for k,(scope, high, low) in enumerate(roots):
        inferred = signs.propagate(high, low)
        if inferred is None:
            if k in omitted:
                raise ValueError("Redundant omitted root")
            continue
        root = scope, *map(tuple,inferred)
        nodes = bits(scope)
        if not nodes or any(s not in range(1,63) for s in nodes):
            raise ValueError("Invalid rooted itinerary")
        if k in omitted:
            verified(ordered_query(pattern,nodes,root,extra=True,feasibility_only=True),z3,seconds)
            continue
        if reduce(or_,nodes) != 63:
            raise ValueError("Unexcluded proper-carrier root")
        live[k] = root
    if not live or not set(omitted) <= set(range(len(roots))):
        raise ValueError("Missing rooted components or extraneous exclusion")
    if not set(blocked) <= set(live):
        raise ValueError("Blocked stratum on a missing root")
    calls = 0
    for k,root in live.items():
        vertices = containing_component(root,live.values())
        if mode == "component":
            cuts = blocked.get(k, ())
            if len(set(cuts)) != len(cuts) or any(not v or v != tuple(sorted(set(v)))
                                                  or not set(v) <= set(vertices) for v in cuts):
                raise ValueError("Invalid excluded positive-mass stratum")
            for active in cuts:
                if rules.excludes(active,root):
                    continue
                inferred = rules.active_record(active,root)
                if inferred is not None:
                    verified(size_biased_query(pattern,active,(root[0],*inferred[1:])),z3,seconds)
                    calls += 1
            verified(joint_size_biased_query(pattern,vertices,root,cuts),z3,seconds)
            calls += 1
            continue
        for size in range(1,len(vertices)+1):
            for active in combinations(vertices,size):
                if rules.excludes(active,root):
                    continue
                inferred = rules.active_record(active,root)
                if inferred is None:
                    continue
                query = size_biased_query(pattern,active,(root[0],*inferred[1:]))
                try:
                    verified(query,z3,seconds)
                except ValueError as exc:
                    raise ValueError(f"Unverified stratum at {key[0]:x}:{key[1]:x}, root {k}, active {active}") from exc
                calls += 1
    return len(live), calls


def controls(z3, seconds):
    row = next(r for r in json.loads((HERE/"witnesses-pruned.json").read_text()) if r["sample"]=="N1")
    a = [list(map(Fraction,line)) for line in row["A"]]
    r = list(map(Fraction,row["r"]))
    pattern = "/".join("".join("+" if x>0 else "-" if x<0 else "0" for x in line) for line in a)
    active = tuple(row["cycle"])
    high, low = [0]*6,[0]*6
    for s in range(63):
        growth = equilibrium(a,r,bits(s))[1]
        for i in range(6):
            if not s >> i & 1:
                (high if growth[i]>0 else low)[i] |= 1 << s
    scope = sum(1<<s for s in active)
    verified(size_biased_query(pattern,active,(scope,high,low),61),z3,seconds,"sat")
    diagonal = "/".join("".join("-" if i==j else "0" for j in range(6)) for i in range(6))
    for fn in (size_biased_query,joint_size_biased_query):
        verified(fn(diagonal,(1,2),(6,[0]*6,[0]*6)),z3,seconds)
    verified(joint_size_biased_query(pattern,active,(scope,high,low),residents=61),z3,seconds,"sat")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scope-command",required=True,nargs="+")
    parser.add_argument("--z3",required=True)
    parser.add_argument("--workers",type=int,default=1)
    parser.add_argument("--seconds",type=int,default=45)
    parser.add_argument("--group-all",action="store_true",
                        help="recheck the two fixed-stratum classes with one grouped formula per root")
    args = parser.parse_args()
    controls(args.z3,args.seconds)
    with (HERE/"size-biased-proofs.tsv").open(encoding="ascii") as file:
        rows = list(csv.DictReader(file,delimiter="\t"))
    keys = [(int(r["support_hex"],16),int(r["negative_hex"],16)) for r in rows]
    with (HERE/"size-biased.tsv").open(encoding="ascii") as file:
        canonical = csv.DictReader(file,delimiter="\t")
        if canonical.fieldnames != ["support_hex","negative_hex"] or keys != [
                (int(r["support_hex"],16),int(r["negative_hex"],16)) for r in canonical]:
            raise ValueError("Canonical lookup and proof settings disagree")
    omitted = [tuple(map(int,r["excluded_roots"].split(","))) if r["excluded_roots"] != "-" else () for r in rows]
    if not keys or keys != sorted(set(keys)) or any(ids != tuple(sorted(set(ids))) for ids in omitted):
        raise ValueError("Expected distinct canonical keys and distinct ordered root exclusions")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)/"keys.tsv"
        path.write_text("".join(f"{a:x}\t{b:x}\n" for a,b in keys),encoding="ascii")
        output = subprocess.check_output([*args.scope_command,"portfolio-closure",str(path),str(args.workers),"120000"],text=True)
    records = list(csv.DictReader(output.splitlines(),delimiter="\t"))
    if [(int(r["support_hex"],16),int(r["negative_hex"],16)) for r in records] != keys:
        raise ValueError("Closure enumerator returned unexpected classes")
    settings = []
    for row in rows:
        data = json.loads(row["excluded_strata"])
        cuts = {int(k):tuple(tuple(active) for active in vals) for k,vals in data.items()}
        if len(cuts) != len(data):
            raise ValueError("Duplicate root in excluded strata")
        mode = row["mode"]
        if mode not in ("component","strata") or mode == "strata" and cuts:
            raise ValueError("Invalid manifest proof mode or fixed-stratum cuts")
        settings.append(("component" if args.group_all else mode,cuts))
    jobs = [(key,r["cycle_support_masks"],dead,args.z3,args.seconds,*setting)
            for key,r,dead,setting in zip(keys,records,omitted,settings)]
    with ProcessPoolExecutor(args.workers) as pool:
        counts = list(pool.map(check,jobs))
    print(f"Verified {len(keys)} size-biased-mixture classes, {sum(k for k,_ in counts)} rooted cycles, "
          f"{sum(n for _,n in counts)} two-solver mixture exclusions, "
          f"{sum(map(len,omitted))} two-solver root-feasibility exclusions and both controls.")


if __name__ == "__main__":
    main()
