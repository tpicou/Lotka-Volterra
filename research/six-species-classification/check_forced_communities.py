"""Regenerate and independently replay all forced-community obligations."""
import argparse
import csv
import hashlib
import json
import subprocess
import tempfile
from collections import Counter
from pathlib import Path

from check_priced_moments import assertion_subset, control_queries, require
from check_priced_refinements import validate_receipt, validate_scope_field
from check_invasion import cvc5_answer, z3_answer
from forced_communities import KEY, obligations
from check_generic_forcing import verify_generic_forcing

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--z3', required=True)
    parser.add_argument('--scope-command', nargs='+', required=True)
    parser.add_argument('--seconds', type=int, default=120)
    args = parser.parse_args()
    verify_generic_forcing()
    with (HERE / 'forced-communities.tsv').open() as stream:
        reader = csv.DictReader(stream, delimiter='\t')
        require(reader.fieldnames == ['support_hex', 'negative_hex'], 'Unexpected table headers')
        keys = [(int(row['support_hex'], 16), int(row['negative_hex'], 16)) for row in reader]
    require(keys and keys == sorted(set(keys)), 'Expected distinct sorted forced-community keys')
    manifests = [json.loads(line) for line in (HERE / 'forced-community-proofs.jsonl').read_text().splitlines()]
    require([(int(row['support_hex'], 16), int(row['negative_hex'], 16)) for row in manifests] == keys,
            'Table and manifest differ')
    receipts = {}
    for line in (HERE / 'forced-community-assertions.jsonl').read_text().splitlines():
        row = json.loads(line)
        validate_receipt(row)
        tag = (int(row['support_hex'], 16), int(row['negative_hex'], 16),
               row['root'], row['method'], tuple(row['supports']))
        require(tag not in receipts, 'Duplicate assertion receipt')
        receipts[tag] = row
    for query, expected in control_queries():
        answers = z3_answer(args.z3, query, args.seconds), cvc5_answer(query, args.seconds)
        require(answers == (expected, expected), f'Failed priced control: {answers}')
    with tempfile.TemporaryDirectory() as temporary:
        path = Path(temporary) / 'keys.tsv'
        path.write_text(''.join(f'{a:x}\t{b:x}\n' for a, b in keys), encoding='ascii')
        text = subprocess.check_output([*args.scope_command, 'portfolio-closure', str(path), '1', '5000000'], text=True)
    reader = csv.DictReader(text.splitlines(), delimiter='\t')
    require(reader.fieldnames == ['support_hex', 'negative_hex', 'cycle_support_masks'],
            'Unexpected scanner headers')
    rows = list(reader)
    require([(int(row['support_hex'], 16), int(row['negative_hex'], 16)) for row in rows] == keys,
            'Scope scanner returned incomplete or mismatched keys')
    counts = Counter()
    for key, manifest, record in zip(keys, manifests, rows):
        validate_scope_field(record['cycle_support_masks'])
        for method, index, active, query in obligations(key, record['cycle_support_masks'], manifest):
            tag = (*key, index, method, active)
            require(tag in receipts, f'Missing assertion receipt: {tag}')
            receipt = receipts.pop(tag)
            digest = hashlib.sha256(query.encode()).hexdigest() if query is not None else None
            require(receipt['sha256'] == digest, f'Regenerated formula hash differs: {tag}')
            if query is not None:
                smaller = query if receipt['indices'] is None else assertion_subset(query, receipt)
                answers = z3_answer(args.z3, smaller, args.seconds), cvc5_answer(smaller, args.seconds)
                require(answers == ('unsat', 'unsat'), f'Failed proof replay: {tag}, {answers}')
            else:
                require(receipt['indices'] is None, 'Unused structural assertion subset')
            counts[method] += 1
        print(f'{key[0]:x}:{key[1]:x} verified', flush=True)
    require(not receipts, 'Extraneous assertion receipts')
    print(f'Verified {len(keys)} pattern, {sum(counts.values())} obligations {dict(sorted(counts.items()))}, and all three controls.')


if __name__ == '__main__':
    main()
