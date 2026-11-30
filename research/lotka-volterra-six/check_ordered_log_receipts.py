"""Regenerate and verify the archived root-specific logarithmic exclusion queries."""
import argparse
import csv
from functools import reduce
from operator import or_
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile

from check_invasion import cvc5_answer, z3_answer
from check_scoped_portfolios import pattern_from_masks
from ordered_mixtures import ordered_query
from principal_signs import PrincipalSigns
from row_dual import parse_scope_field

HERE = Path(__file__).resolve().parent


def verify(job):
    pattern, record, vertices, digest, z3, seconds = job
    query = ordered_query(pattern,vertices,record,False,True,log_scales=True)
    if sha256(query.encode("ascii")).hexdigest() != digest:
        raise ValueError(f"Regenerated SMT formula differs for supports {vertices}")
    if z3_answer(z3,query,seconds) != "unsat" or cvc5_answer(query,seconds) != "unsat":
        raise ValueError(f"Unverified logarithmic query on {vertices}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scope-command",required=True,nargs="+")
    parser.add_argument("--z3",required=True)
    parser.add_argument("--seconds",type=int,default=120)
    parser.add_argument("--workers",type=int,default=1)
    args = parser.parse_args()
    with (HERE/"ordered-log-receipts.tsv").open(encoding="ascii") as stream:
        rows = [(int(r["support_hex"],16),int(r["negative_hex"],16),int(r["root_index"]),
                 tuple(map(int,r["active_supports"].split(","))),r["query_sha256"])
                for r in csv.DictReader(stream,delimiter="\t")]
    identities = [(a,b,root,v) for a,b,root,v,_ in rows]
    if not rows or identities != sorted(set(identities)):
        raise ValueError("Expected distinct root/active-support records in numeric order")
    keys = sorted({(a,b) for a,b,_,_,_ in rows})
    if keys != [(0x66a908420,0x62808000)] or len(rows) != 90:
        raise ValueError("Expected the 90 archived queries for the eleven-interaction example")
    with tempfile.TemporaryDirectory() as tmp:
        infile = Path(tmp)/"cases.tsv"
        infile.write_text("".join(f"{a:x}\t{b:x}\n" for a,b in keys),encoding="ascii")
        scan = subprocess.run([*args.scope_command,"portfolio-closure",str(infile),str(args.workers),"120000"],
                              text=True,capture_output=True,check=True)
    generated = list(csv.DictReader(scan.stdout.splitlines(),delimiter="\t"))
    if sorted((int(r["support_hex"],16),int(r["negative_hex"],16)) for r in generated) != keys:
        raise ValueError("Scanner returned different pattern keys")
    records = {}
    for row in generated:
        a,b = int(row["support_hex"],16),int(row["negative_hex"],16)
        pattern = pattern_from_masks(a,b)
        if not row["cycle_support_masks"] or row["cycle_support_masks"] == "LIMIT":
            raise ValueError("Incomplete scope enumeration")
        signs = PrincipalSigns(pattern)
        for root,(scope,high,low) in enumerate(parse_scope_field(row["cycle_support_masks"])):
            propagated = signs.propagate(high,low)
            if propagated is not None:
                records[a,b,root] = (pattern,(scope,*propagated))
    jobs = []
    for a,b,root,vertices,digest in rows:
        if tuple(sorted(set(vertices))) != vertices or not vertices or not all(0 < s < 63 for s in vertices):
            raise ValueError("Invalid active support tuple")
        pattern,record = records[a,b,root]
        cycle,high,low = record
        compatible = [candidate[0] for (x,y,_),(_,candidate) in records.items()
                      if (x,y) == (a,b) and not any(h & l2 or l & h2
                          for h,l,h2,l2 in zip(high,low,candidate[1],candidate[2]))]
        component = cycle
        while (enlarged := reduce(or_,(v for v in compatible if v & component),component)) != component:
            component = enlarged
        if not all(component >> s & 1 for s in vertices):
            raise ValueError("The recorded stratum lies outside the reconstructed component")
        jobs.append((pattern,record,vertices,digest,args.z3,args.seconds))
    with ProcessPoolExecutor(max_workers=args.workers) as executor:
        for _ in executor.map(verify,jobs):
            pass
    print(f"Reconstructed and independently excluded {len(rows)} logarithmic root/active-support queries.")


if __name__ == "__main__":
    main()
