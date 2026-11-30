"""Regenerate and independently replay the additional ordinary priced certificates."""
import argparse
import csv
import hashlib
import json
import re
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

HERE=Path(__file__).resolve().parent
RESEARCH=HERE if (HERE/'priced_moments.py').exists() else HERE.parents[1]
sys.path.insert(0,str(RESEARCH))
from check_priced_moments import assertion_subset, control_queries, obligations, require
from check_invasion import cvc5_answer,z3_answer
from row_dual import parse_scope_field


def validate_scope_field(field):
    records=parse_scope_field(field)
    require(records and len(records)==len(set(records)),'Empty or duplicated root records')
    for scope,high,low in records:
        require(0<scope<2**63 and scope&1==0,'Root contains an invalid boundary support')
        require(all(0<=v<2**64 for v in (*high,*low)),'Growth sign mask exceeds six-species bounds')
    canonical=','.join(f'{scope:x}:'+ '+'.join(f'{v:x}' for v in high)+':'+ '+'.join(f'{v:x}' for v in low)
                       for scope,high,low in records)
    require(canonical==field,'Noncanonical cycle scanner field')


def validate_receipt(row):
    require(set(row)=={'support_hex','negative_hex','root','method','supports','sha256','indices'},
            'Unexpected assertion receipt fields')
    require(all(type(row[k]) is str and re.fullmatch(r'(0|[1-9a-f][0-9a-f]*)',row[k])
                for k in ('support_hex','negative_hex')),'Invalid receipt pattern key')
    require(type(row['root']) is int and row['root']>=0 and type(row['method']) is str,'Invalid receipt tag')
    supports=row['supports']
    require(type(supports) is list and all(type(s) is int and 1<=s<63 for s in supports)
            and supports==sorted(set(supports)),'Invalid receipt support list')
    digest=row['sha256']
    require(digest is None or type(digest) is str and re.fullmatch(r'[0-9a-f]{64}',digest),'Invalid formula digest')
    indices=row['indices']
    require(indices is None or type(indices) is list and indices and
            all(type(i) is int and i>=0 for i in indices) and indices==sorted(set(indices)),
            'Invalid assertion selection')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--z3',required=True)
    parser.add_argument('--scope-command',nargs='+',required=True)
    parser.add_argument('--seconds',type=int,default=120)
    args=parser.parse_args()
    with (HERE/'priced-refinements.tsv').open() as stream:
        reader=csv.DictReader(stream,delimiter='\t')
        require(reader.fieldnames==['support_hex','negative_hex'],'Unexpected certificate table headers')
        keys=[(int(row['support_hex'],16),int(row['negative_hex'],16)) for row in reader]
    require(keys and keys==sorted(set(keys)),'Expected distinct sorted certificate keys')
    manifests=[json.loads(line) for line in (HERE/'priced-refinement-proofs.jsonl').read_text().splitlines()]
    require([(int(r['support_hex'],16),int(r['negative_hex'],16)) for r in manifests]==keys,
            'Certificate table and proof manifest differ')
    receipts={}
    for line in (HERE/'priced-refinement-assertions.jsonl').read_text().splitlines():
        row=json.loads(line)
        validate_receipt(row)
        tag=(int(row['support_hex'],16),int(row['negative_hex'],16),row['root'],row['method'],tuple(row['supports']))
        require(tag not in receipts,'Duplicate assertion receipt')
        receipts[tag]=row
    for query,expected in control_queries():
        answers=z3_answer(args.z3,query,args.seconds),cvc5_answer(query,args.seconds)
        require(answers==(expected,expected),f'Failed priced control: {answers}')
    with tempfile.TemporaryDirectory() as temporary:
        path=Path(temporary)/'keys.tsv'
        path.write_text(''.join(f'{a:x}\t{b:x}\n' for a,b in keys),encoding='ascii')
        text=subprocess.check_output([*args.scope_command,'portfolio-closure',str(path),'1','5000000'],text=True)
    reader=csv.DictReader(text.splitlines(),delimiter='\t')
    require(reader.fieldnames==['support_hex','negative_hex','cycle_support_masks'],'Unexpected scanner headers')
    rows=list(reader)
    require([(int(r['support_hex'],16),int(r['negative_hex'],16)) for r in rows]==keys,
            'Scope scanner returned incomplete or mismatched keys')
    counts=Counter()
    for key,manifest,record in zip(keys,manifests,rows):
        validate_scope_field(record['cycle_support_masks'])
        for method,index,active,query in obligations(key,record['cycle_support_masks'],manifest):
            tag=(*key,index,method,active)
            require(tag in receipts,f'Missing assertion receipt: {tag}')
            receipt=receipts.pop(tag)
            digest=hashlib.sha256(query.encode()).hexdigest() if query is not None else None
            require(receipt['sha256']==digest,f'Regenerated formula hash differs: {tag}')
            if query is not None:
                # Deleting assertions weakens a formula. UNSAT of this exact
                # regenerated subset therefore refutes the complete formula.
                smaller=query if receipt['indices'] is None else assertion_subset(query,receipt)
                answers=z3_answer(args.z3,smaller,args.seconds),cvc5_answer(smaller,args.seconds)
                require(answers==('unsat','unsat'),f'Failed proof replay: {tag}, {answers}')
            else:
                require(receipt['indices'] is None,'Unused structural assertion subset')
            counts[method]+=1
        print(f'{key[0]:x}:{key[1]:x} verified',flush=True)
    require(not receipts,'Extraneous assertion receipts')
    print(f'Verified {len(keys)} patterns, {sum(counts.values())} obligations {dict(sorted(counts.items()))}, and all three controls.')


if __name__=='__main__':
    main()
