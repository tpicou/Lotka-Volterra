"""Regenerate rooted cycles and verify endpoint exclusions by signed abundance differences."""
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
from check_endpoint_growth import bits, candidate_edges, containing_component, has_spanning_cycle
from check_scoped_portfolios import pattern_from_masks
from comparison_growth import ComparisonGrowth, basis_signs, normalized_basis
from principal_signs import PrincipalSigns
from row_dual import parse_scope_field
from witness_faces import determinant, equilibrium

HERE = Path(__file__).resolve().parent


def verify(job):
    graph, negative, instructions, field = job
    pattern = pattern_from_masks(graph,negative)
    if canonical_masks(pattern.split("/")) != (graph,negative):
        raise ValueError("Invalid canonical masks")
    stages = {}
    for entry in instructions.split(";"):
        raw,unions = entry.split(":")
        index = int(raw)
        if index in stages:
            raise ValueError("Duplicate root branch")
        if "@" in unions:
            basis_text,unions = unions.split("@")
            mode,basis = basis_text[0],tuple(map(int,basis_text[1:].split(".")))
            groups = unions.split("/")
            if len(groups) != 3:
                raise ValueError("Incomplete shared minor signs")
            stages[index] = [((mode,basis,sign),tuple(map(int,g.split(","))))
                             for sign,g in zip((1,-1,0),groups)]
        else:
            stages[index] = [(None,tuple(map(int,unions.split(","))))]
    signs = PrincipalSigns(pattern)
    live = {}
    for index,(scope,high,low) in enumerate(parse_scope_field(field)):
        inferred = signs.propagate(high,low)
        if inferred is not None:
            if not scope or any(s not in range(1,63) for s in bits(scope)) or reduce(or_,bits(scope)) != 63:
                raise ValueError("Unexpected cycle or unexcluded proper-facet cycle")
            live[index] = (scope,*inferred)
    if not live or set(stages) != set(live):
        raise ValueError("Rooted cycle coverage differs from the enumerator")
    solvers = {None:ComparisonGrowth(pattern)}
    strata = 0
    for index,root in live.items():
        scope,high,low = root
        ambient = containing_component(root,live.values())
        edges = candidate_edges(scope,high,low)
        if not has_spanning_cycle(scope,edges):
            raise ValueError("Root literals do not recover the original cycle")
        for split,unions in stages[index]:
            if split not in solvers:
                solvers[split] = ComparisonGrowth(pattern,split)
            solver = solvers[split]
            removed = set(unions)
            if len(removed) != len(unions) or not removed <= {s|t for s,t in edges}:
                raise ValueError("Invalid blocked union")
            for residents in removed:
                for n in range(1,len(ambient)+1):
                    for active in combinations(ambient,n):
                        if not solver.excludes(active,residents,high,low):
                            raise ValueError(f"Unexcluded mixture for {graph:x}:{negative:x}, root {index}, support {active}, union {residents}")
                        strata += 1
            if has_spanning_cycle(scope,{(s,t) for s,t in edges if s|t not in removed}):
                raise ValueError("A spanning cycle survives")
    return len(live),strata


def rational_control(data):
    row = next(r for r in json.loads(data.read_text()) if r["sample"]=="N1")
    a = [list(map(Fraction,r)) for r in row["A"]]
    b = list(map(Fraction,row["r"]))
    ordinary = control_matrix(a,b,row["cycle"],False)
    augmented = [r.copy() for r in a]
    augmented[0][1] = Fraction(1,100)
    return ordinary + control_matrix(augmented,b,row["cycle"],True)


def control_matrix(a, b, cycle, shared):
    for size in range(1,7):
        for subset in combinations(range(6),size):
            if (-1)**size*determinant([[a[i][j] for j in subset] for i in subset]) <= 0:
                raise ValueError("Rational control is not a P-matrix")
    if min(equilibrium(a,b,range(6))[0]) <= 0:
        raise ValueError("Missing positive rational reference equilibrium")
    rate = {s:equilibrium(a,b,bits(s))[1] for s in range(63)}
    high = tuple(sum(1<<s for s in range(63) if not s>>i&1 and rate[s][i]>0) for i in range(6))
    low = tuple(sum(1<<s for s in range(63) if not s>>i&1 and rate[s][i]<=0) for i in range(6))
    nodes = tuple(sorted(cycle))
    if any(equilibrium(a,b,bits(s))[0][i] <= 0 for s in nodes for i in bits(s)):
        raise ValueError("Infeasible rational occupation control support")
    pattern = "/".join("".join("+" if x>0 else "-" if x<0 else "0" for x in r) for r in a)
    solvers = [ComparisonGrowth(pattern)]
    if shared:
        sign_matrix = [[(x>0)-(x<0) for x in r] for r in a]
        mixed = next(B for B in combinations(range(12),6) if len(basis_signs(sign_matrix,B))>1)
        graph = [[Fraction(int(i==j)) for j in range(6)] for i in range(6)] + a
        minor = determinant([graph[i] for i in mixed])
        sign = (minor>0)-(minor<0)
        _,orientation = normalized_basis(sign_matrix,mixed)
        solvers.extend((ComparisonGrowth(pattern,("D",mixed,sign)),
                        ComparisonGrowth(pattern,("L",mixed,sign*orientation))))
    tested = 0
    for missing in range(1,6):
        rows = [[rate[s][i] for s in nodes] for i in range(1,6)]
        right = [Fraction(-int(i==missing)) for i in range(1,6)]
        den = determinant(rows)
        mass = [determinant([r[:j]+[v]+r[j+1:] for r,v in zip(rows,right)])/den for j in range(len(nodes))]
        if not all(v>0 for v in mass) or not all(sum(w*t for w,t in zip(mass,r))==v for r,v in zip(rows,right)):
            raise ValueError("Invalid rational endpoint control")
        if any(solver.excludes(nodes,63^(1<<missing),high,low) for solver in solvers):
            raise ValueError("Excluded a rationally realized endpoint mixture")
        tested += 1
    return tested


def run(command, workers, manifest, proof_table):
    with proof_table.open(encoding="ascii") as stream:
        rows = list(csv.DictReader(stream,delimiter="\t"))
    keys = [(int(r["support_hex"],16),int(r["negative_hex"],16)) for r in rows]
    with manifest.open(encoding="ascii") as stream:
        lookup = [(int(r["support_hex"],16),int(r["negative_hex"],16)) for r in csv.DictReader(stream,delimiter="\t")]
    if not keys or keys != sorted(set(keys)) or keys != lookup:
        raise ValueError("Expected distinct ordered comparison keys")
    with tempfile.TemporaryDirectory() as tmp:
        filename = Path(tmp)/"input.tsv"
        filename.write_text("".join(f"{g:x}\t{n:x}\n" for g,n in keys),encoding="ascii")
        proc = subprocess.run([*command,"portfolio-closure",str(filename),str(workers),"120000"],
                              text=True,capture_output=True,check=True)
    scanner = list(csv.DictReader(proc.stdout.splitlines(),delimiter="\t"))
    if [(int(r["support_hex"],16),int(r["negative_hex"],16)) for r in scanner] != keys:
        raise ValueError("Path enumerator returned a different list of classes")
    jobs = [(*key,row["blocked_unions"],found["cycle_support_masks"]) for key,row,found in zip(keys,rows,scanner)]
    with ProcessPoolExecutor(max_workers=workers) as pool:
        totals = list(pool.map(verify,jobs))
    return len(keys),sum(x for x,_ in totals),sum(y for _,y in totals)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scope-command",required=True,nargs="+",help="AnchorScopes executable, optionally preceded by mono")
    parser.add_argument("--workers",type=int,default=1)
    parser.add_argument("--manifest",type=Path,default=HERE/"compare-growth.tsv")
    parser.add_argument("--control-data",type=Path,default=HERE/"witnesses-pruned.json")
    parser.add_argument("--proof-table",type=Path,default=HERE/"compare-growth-proofs.tsv")
    args = parser.parse_args()
    controls = rational_control(args.control_data)
    classes,roots,strata = run(args.scope_command,args.workers,args.manifest,args.proof_table)
    print(f"Verified {classes} signed-comparison classes, {roots} rooted cycles, {strata} active strata and {controls} rational control mixtures.")
