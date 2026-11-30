"""Verify infeasibility of designated proper-carrier cycles independently of mixture repulsion."""
import argparse
import csv
from concurrent.futures import ProcessPoolExecutor
from functools import reduce
from operator import or_
from pathlib import Path
import subprocess
import tempfile

from anchored_graph import canonical_masks
from check_invasion import cvc5_answer, z3_answer
from check_scoped_portfolios import pattern_from_masks
from ordered_mixtures import ordered_query
from principal_signs import PrincipalSigns
from row_dual import parse_scope_field

HERE = Path(__file__).resolve().parent


def check(job):
    a,b,field,indices,z3,seconds = job
    pattern = pattern_from_masks(a,b)
    if field == "LIMIT" or canonical_masks(pattern.split("/")) != (a,b):
        raise ValueError("Incomplete enumeration or noncanonical case")
    if not field:
        if indices:
            raise ValueError("Expected cycles on an acyclic pattern")
        return 0
    signs = PrincipalSigns(pattern)
    found = []
    for index,(scope,high,low) in enumerate(parse_scope_field(field)):
        nodes = tuple(s for s in range(1,63) if scope >> s & 1)
        if not nodes or sum(1 << s for s in nodes) != scope:
            raise ValueError("Malformed itinerary support list")
        if reduce(or_,nodes) == 63:
            continue
        propagated = signs.propagate(high,low)
        if propagated is None:
            continue
        query = ordered_query(pattern,nodes,(scope,*propagated),extra=True,feasibility_only=True)
        if (z3_answer(z3,query,seconds),cvc5_answer(query,seconds)) != ("unsat","unsat"):
            raise ValueError(f"Unverified proper-carrier root at {a:x}/{b:x}/{index}")
        found.append(index)
    if tuple(found) != indices:
        raise ValueError("The proper roots regenerated from this pattern differ from the manifest")
    return len(found)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--scope-command",required=True,nargs="+")
    p.add_argument("--z3",required=True)
    p.add_argument("--seconds",type=int,default=30)
    p.add_argument("--workers",type=int,default=1)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--whole",dest="whole",action="store_true",help="Scan the historical 680-case frontier (default)")
    mode.add_argument("--listed-only",dest="whole",action="store_false",help="Replay just the cases with proper roots")
    p.set_defaults(whole=True)
    args = p.parse_args()
    with (HERE/"proper-cycle-orders.tsv").open(encoding="ascii") as f:
        rows = [(int(r["support_hex"],16),int(r["negative_hex"],16),tuple(map(int,r["proper_roots"].split(","))))
                for r in csv.DictReader(f,delimiter="\t")]
    keys = [(a,b) for a,b,_ in rows]
    if not keys or keys != sorted(set(keys)) or any(v != tuple(sorted(set(v))) for _,_,v in rows):
        raise ValueError("Expected canonical keys and distinct proper roots in numeric order")
    if args.whole:
        from historical_frontier import original_keys
        todo = sorted(original_keys())
        if len(todo) != 680 or len(set(todo)) != 680 or not set(keys) <= set(todo):
            raise ValueError("The reconstructed historical frontier differs from the expected 680 cases")
    else:
        todo = keys

    def enumerate_paths(selected, limit, infile):
        infile.write_text("".join(f"{a:x}\t{b:x}\n" for a,b in selected),encoding="ascii")
        scan = subprocess.run([*args.scope_command,"portfolio-closure",str(infile),str(args.workers),str(limit)],
                              capture_output=True,text=True,check=True)
        generated = [(int(r["support_hex"],16),int(r["negative_hex"],16),r["cycle_support_masks"])
                     for r in csv.DictReader(scan.stdout.splitlines(),delimiter="\t")]
        if sorted((a,b) for a,b,_ in generated) != selected:
            raise ValueError("Itinerary scanner returned different keys")
        return {(a,b):field for a,b,field in generated}

    with tempfile.TemporaryDirectory() as tmp:
        inp = Path(tmp)/"cases.tsv"
        fields = enumerate_paths(todo,120000,inp)
        long = sorted(key for key,field in fields.items() if field == "LIMIT")
        if long:
            fields.update(enumerate_paths(long,5000000,inp))
    lookup = {(a,b):v for a,b,v in rows}
    jobs = [(a,b,fields[a,b],lookup.get((a,b),()),args.z3,args.seconds) for a,b in todo]
    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        count = sum(ex.map(check,jobs))
    print(f"Rebuilt {len(jobs)} complete itinerary lists, including {len(long)} extended enumerations. "
          f"Both solvers excluded all {count} surviving proper-carrier roots in {len(rows)} patterns.")


if __name__ == "__main__":
    main()
