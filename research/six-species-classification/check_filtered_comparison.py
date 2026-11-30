"""Verify feasibility-filtered endpoint conclusions against the complete rooted-cycle list."""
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
from check_scoped_portfolios import pattern_from_masks
from comparison_growth import ComparisonGrowth
from ordered_mixtures import ordered_query
from principal_signs import PrincipalSigns
from row_dual import parse_scope_field


HERE = Path(__file__).resolve().parent


def replay(job):
    key,field,infeasible,peel,z3,seconds = job
    pattern = pattern_from_masks(*key)
    if canonical_masks(pattern.split("/")) != key:
        raise ValueError("Noncanonical pattern")
    signs = PrincipalSigns(pattern)
    live = {}
    for index,(scope,h,l) in enumerate(parse_scope_field(field)):
        values = signs.propagate(h,l)
        if values is not None:
            nodes = bits(scope)
            if not nodes or any(s not in range(1,63) for s in nodes):
                raise ValueError("Invalid cycle support")
            live[index] = (scope,*values)
    excluded = [int(x) for x in infeasible.split(",") if x]
    if len(set(excluded)) != len(excluded) or not set(excluded) <= set(live):
        raise ValueError("Invalid or duplicate feasibility exclusion")
    for index in excluded:
        root = live.pop(index)
        query = ordered_query(pattern,bits(root[0]),root,extra=True,feasibility_only=True)
        answers = z3_answer(z3,query,seconds),cvc5_answer(query,seconds)
        if answers != ("unsat","unsat"):
            raise ValueError(f"Feasibility solvers returned {answers} on {key}, root {index}")
    if any(reduce(or_,bits(scope)) != 63 for scope,_,_ in live.values()):
        raise ValueError("Unexcluded proper-facet cycle")
    solver = ComparisonGrowth(pattern)
    tests = 0
    count = 0
    for entry in peel.split(";") if peel else ():
        index,cut = entry.split(":")
        index = int(index)
        if index not in live:
            raise ValueError("Unexpected or repeated rooted-cycle exclusion")
        root = live[index]
        scope,high,low = root
        ambient = containing_component(root,live.values())
        edges = candidate_edges(scope,high,low)
        cut = tuple(map(int,cut.split(",")))
        if (not has_spanning_cycle(scope,edges) or not cut or len(set(cut)) != len(cut)
                or not set(cut) <= {s|t for s,t in edges}):
            raise ValueError("Malformed root cut")
        for residents in cut:
            for n in range(1,len(ambient)+1):
                for active in combinations(ambient,n):
                    if not solver.excludes(active,residents,high,low):
                        raise ValueError(f"Comparison remains possible on {key}, root {index}, active {active}")
                    tests += 1
        if has_spanning_cycle(scope,{(s,t) for s,t in edges if s|t not in cut}):
            raise ValueError("A spanning cycle survives")
        del live[index]
        count += 1
    if live:
        raise ValueError("Unresolved cycle in filtered comparison manifest")
    return len(excluded),count,tests


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scope-command",required=True,nargs="+",help="AnchorScopes executable, optionally preceded by mono")
    parser.add_argument("--workers",type=int,default=1)
    parser.add_argument("--z3",required=True)
    parser.add_argument("--seconds",type=int,default=30)
    parser.add_argument("--manifest",type=Path,default=HERE/"filtered-comparison.tsv")
    parser.add_argument("--proof-table",type=Path,default=HERE/"filtered-comparison-proofs.tsv")
    args = parser.parse_args()
    with args.proof_table.open(encoding="ascii") as stream:
        rows = list(csv.DictReader(stream,delimiter="\t"))
    keys = [(int(r["support_hex"],16),int(r["negative_hex"],16)) for r in rows]
    with args.manifest.open(encoding="ascii") as stream:
        reader = csv.DictReader(stream,delimiter="\t")
        if reader.fieldnames != ["support_hex","negative_hex"] or keys != [
                (int(r["support_hex"],16),int(r["negative_hex"],16)) for r in reader]:
            raise ValueError("Comparison proof table and lookup disagree")
    if not keys or keys != sorted(set(keys)):
        raise ValueError("Expected distinct canonical keys in numeric order")

    def scan(needed,limit,filename):
        filename.write_text("".join(f"{g:x}\t{n:x}\n" for g,n in needed),encoding="ascii")
        result = subprocess.run([*args.scope_command,"portfolio-closure",str(filename),str(args.workers),str(limit)],
                                capture_output=True,text=True,check=True)
        found = [(int(r["support_hex"],16),int(r["negative_hex"],16),r["cycle_support_masks"])
                 for r in csv.DictReader(result.stdout.splitlines(),delimiter="\t")]
        if [(g,n) for g,n,_ in found] != needed:
            raise ValueError("Scanner and manifest keys disagree")
        return {(g,n):v for g,n,v in found}

    with tempfile.TemporaryDirectory() as directory:
        input_file = Path(directory)/"input.tsv"
        fields = scan(keys,120000,input_file)
        long = [key for key,v in fields.items() if v=="LIMIT"]
        if long:
            fields.update(scan(long,5000000,input_file))
    jobs = [(key,fields[key],r["infeasible_roots"],r["ordered_cuts"],args.z3,args.seconds)
            for key,r in zip(keys,rows)]
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        answers = list(pool.map(replay,jobs))
    totals = tuple(map(sum,zip(*answers)))
    print(f"Verified {len(keys)} filtered comparison classes, {totals[0]} two-solver root exclusions, "
          f"{totals[1]} cycle cuts and {totals[2]} support-stratum checks.")
