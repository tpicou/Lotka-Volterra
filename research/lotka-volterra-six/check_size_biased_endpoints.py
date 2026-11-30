"""Check which return edges are incompatible with size-biased occupation measures."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import csv
from fractions import Fraction
from functools import reduce
import json
from operator import or_
from pathlib import Path
import subprocess
import tempfile

from anchored_graph import canonical_masks
from check_endpoint_growth import bits, candidate_edges, containing_component, has_spanning_cycle
from check_scoped_portfolios import pattern_from_masks
from check_size_biased import verified
from joint_size_biased import joint_size_biased_query
from ordered_mixtures import ordered_query
from principal_signs import PrincipalSigns
from row_dual import parse_scope_field
from witness_faces import equilibrium

HERE = Path(__file__).resolve().parent


def check(job):
    key, field, omitted, blocked, z3, seconds = job
    pattern = pattern_from_masks(*key)
    if canonical_masks(pattern.split("/")) != key or not field or field == "LIMIT":
        raise ValueError("Incomplete cycle list or noncanonical pattern")
    raw = parse_scope_field(field)
    if tuple(sorted(set(omitted))) != omitted or not set(omitted) <= set(range(len(raw))):
        raise ValueError("Invalid omitted root indices")
    signs = PrincipalSigns(pattern)
    live = {}
    for index, (scope, high, low) in enumerate(raw):
        inferred = signs.propagate(high,low)
        if inferred is None:
            if index in omitted:
                raise ValueError("Redundant omitted root")
            continue
        root = scope, *map(tuple,inferred)
        vertices = bits(scope)
        if not vertices or any(s not in range(1,63) for s in vertices):
            raise ValueError("Invalid rooted itinerary")
        if index in omitted:
            verified(ordered_query(pattern,vertices,root,extra=True,feasibility_only=True),z3,seconds)
        else:
            if reduce(or_,vertices) != 63:
                raise ValueError("Unexcluded proper-carrier cycle")
            live[index] = root
    if not live or set(live) != set(blocked):
        raise ValueError("Incomplete or extraneous root certificate")

    claims = 0
    for index,root in live.items():
        endpoints = blocked[index]
        if not endpoints or tuple(sorted(set(endpoints))) != endpoints:
            raise ValueError("Duplicate or empty endpoint list")
        edges = candidate_edges(*root)
        if not has_spanning_cycle(root[0],edges):
            raise ValueError("Root has no compatible spanning order")
        if endpoints != (0,):
            if not set(endpoints) <= {s | t for s,t in edges}:
                raise ValueError("Invalid protected endpoint")
            remaining = {(s,t) for s,t in edges if s | t not in endpoints}
            if has_spanning_cycle(root[0],remaining):
                raise ValueError("An unblocked spanning cycle survives")
        vertices = containing_component(root,live.values())
        for union in endpoints:
            # This equality is compiled into the SMT formula itself.
            query = joint_size_biased_query(pattern,vertices,root,residents=union)
            verified(query,z3,seconds)
            claims += 1
    return len(live),claims


def control(z3, seconds):
    data = json.loads((HERE/"witnesses-pruned.json").read_text(encoding="utf-8"))
    row = next(r for r in data if r["sample"]=="N1")
    mat = [list(map(Fraction,line)) for line in row["A"]]
    intrinsic = list(map(Fraction,row["r"]))
    pattern = "/".join("".join("+" if x>0 else "-" if x<0 else "0" for x in line) for line in mat)
    active = tuple(row["cycle"])
    high, low = [0]*6, [0]*6
    for s in range(63):
        growth = equilibrium(mat,intrinsic,bits(s))[1]
        for i in range(6):
            if not s >> i & 1:
                (high if growth[i]>0 else low)[i] |= 1 << s
    root = sum(1 << s for s in active), high, low
    # The N1 example admits a return with negative species-1 growth.
    # Protecting that same species makes the strict-growth control impossible.
    for union,expected in ((61,"sat"),(63,"unsat")):
        query = joint_size_biased_query(pattern,active,root,residents=union)
        prefix,separator,tail = query.partition("(check-sat)")
        if not separator or tail.strip():
            raise ValueError("Malformed endpoint control query")
        verified(prefix+"(assert (< g1_64 0))\n(check-sat)\n",z3,seconds,expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scope-command",nargs="+",required=True)
    parser.add_argument("--z3",required=True)
    parser.add_argument("--workers",type=int,default=1)
    parser.add_argument("--seconds",type=int,default=45)
    args = parser.parse_args()
    control(args.z3,args.seconds)
    with (HERE/"size-biased-endpoint-proofs.tsv").open(encoding="ascii") as stream:
        rows = list(csv.DictReader(stream,delimiter="\t"))
    keys = [(int(r["support_hex"],16),int(r["negative_hex"],16)) for r in rows]
    with (HERE/"size-biased-endpoints.tsv").open(encoding="ascii") as stream:
        lookup = csv.DictReader(stream,delimiter="\t")
        if lookup.fieldnames != ["support_hex","negative_hex"] or keys != [
                (int(r["support_hex"],16),int(r["negative_hex"],16)) for r in lookup]:
            raise ValueError("Canonical lookup and proof settings disagree")
    if not keys or keys != sorted(set(keys)):
        raise ValueError("Expected distinct canonical classes")
    settings = []
    for row in rows:
        omitted = tuple(map(int,row["excluded_roots"].split(","))) if row["excluded_roots"]!="-" else ()
        blocked = {}
        for entry in row["blocked_unions"].split(";"):
            index,unions = entry.split(":")
            if int(index) in blocked:
                raise ValueError("Duplicate rooted path in certificate")
            blocked[int(index)] = tuple(map(int,unions.split(",")))
        settings.append((omitted,blocked))
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)/"keys.tsv"
        path.write_text("".join(f"{g:x}\t{n:x}\n" for g,n in keys),encoding="ascii")
        output = subprocess.check_output(
            [*args.scope_command,"portfolio-closure",str(path),str(args.workers),"120000"],text=True)
    fields = list(csv.DictReader(output.splitlines(),delimiter="\t"))
    if [(int(r["support_hex"],16),int(r["negative_hex"],16)) for r in fields] != keys:
        raise ValueError("Unexpected itinerary enumeration keys")
    jobs = [(key,r["cycle_support_masks"],*option,args.z3,args.seconds)
            for key,r,option in zip(keys,fields,settings)]
    with ProcessPoolExecutor(args.workers) as pool:
        counts = list(pool.map(check,jobs))
    print(f"Verified {len(keys)} size-biased endpoint classes, {sum(n for n,_ in counts)} rooted cycles, "
          f"{sum(c for _,c in counts)} two-solver mixture exclusions and two complementary endpoint controls.")


if __name__=="__main__":
    main()
