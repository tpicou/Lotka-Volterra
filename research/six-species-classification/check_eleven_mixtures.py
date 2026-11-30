"""Replay boundary-mixture certificates using exact finite-support exclusions."""
import argparse
import csv
import hashlib
import json
import re
import subprocess
import sys
import tempfile
from collections import Counter
from functools import reduce
from itertools import combinations
from operator import or_
from pathlib import Path

HERE=Path(__file__).resolve().parent
RESEARCH=HERE if (HERE/'priced_moments.py').exists() else HERE.parents[1]
sys.path.insert(0,str(RESEARCH))
from check_priced_moments import assertion_subset, control_queries, require
from anchored_graph import canonical_masks
from check_endpoint_growth import bits, containing_component
from check_ordered_mixtures import FastRules
from check_scoped_portfolios import pattern_from_masks
from check_invasion import cvc5_answer,z3_answer
from four_supports import excludes as four_support_excludes, verify_four_supports
from five_supports import excludes as five_support_excludes, verify_five_supports
from optimal_charts import chart_query
from ordered_mixtures import ordered_query
from priced_moments import fixed_query, grouped_query
from row_dual import parse_scope_field
from size_biased import size_biased_query
from generic_forced_communities import forced_scope as generic_forced_scope
from downward_terminal import KEYS as DOWNWARD_TERMINAL_KEYS, excludes as downward_terminal_excludes
from downward_coupled import KEYS as DOWNWARD_COUPLED_KEYS, excludes as downward_coupled_excludes

from h09_gate import excludes as h09_excludes
from h14_coupled import KEYS as H14_KEYS, excludes as h14_excludes
from minimal_distinct import KEYS as DISTINCT_KEYS, excludes as minimal_distinct_excludes

MINIMAL_EXCLUSIONS = {
    'h09-terminal': h09_excludes,
    'h14-coupled': h14_excludes,
    'minimal-distinct': minimal_distinct_excludes,
}
DOWNWARD_EXCLUSIONS = {
    'downward-terminal-k0': downward_terminal_excludes,
    'downward-coupled': downward_coupled_excludes,
}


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


def obligations(key,field,manifest):
    """Require complete roots and remove only separately verified selectors."""
    require(type(manifest) is dict and set(manifest)=={'support_hex','negative_hex','excluded_roots','roots'},
            'Unexpected manifest fields')
    require((manifest['support_hex'],manifest['negative_hex'])==(f'{key[0]:x}',f'{key[1]:x}'),
            'Noncanonical manifest key')
    validate_scope_field(field)
    pattern=pattern_from_masks(*key)
    require(canonical_masks(pattern.split('/'))==key,'Noncanonical sign pattern')
    fast=FastRules(pattern)
    removed=manifest['excluded_roots']
    require(type(removed) is list and all(type(i) is int and i>=0 for i in removed)
            and removed==sorted(set(removed)),'Malformed excluded roots')
    roots={};checked=set()
    for index,(scope,high,low) in enumerate(parse_scope_field(field)):
        inferred=fast.signs.propagate(high,low)
        if inferred is None: continue
        root=(scope,*map(tuple,inferred))
        nodes=tuple(bits(scope))
        require(nodes and all(1<=s<63 for s in nodes),'Invalid rooted support')
        if index in removed:
            checked.add(index)
            yield 'feasibility',index,(),ordered_query(pattern,nodes,root,True,feasibility_only=True)
        else:
            require(reduce(or_,nodes)==63,'Unexcluded proper-carrier cycle')
            roots[index]=root
    require(checked==set(removed),'Unused omitted root')
    branches=manifest['roots']
    require(type(branches) is list and all(type(b) is dict and set(b) in ({'index','cuts'}, {'index','cuts','driver_order'}) for b in branches),
            'Unexpected root branch fields')
    require(roots and all(type(b['index']) is int for b in branches)
            and [b['index'] for b in branches]==sorted(roots),'Missing or repeated rooted branch')
    for branch in branches:
        index=branch['index'];root=roots[index]
        vertices=tuple(containing_component(root,roots.values()))
        require(type(branch['cuts']) is list,'Malformed fixed-support cuts')
        if 'driver_order' in branch:
            from driver_order import excludes_root as driver_excludes
            physical=fast.active_record(tuple(bits(root[0])),root)
            require(not branch['cuts'] and physical is not None
                    and driver_excludes(pattern,physical,branch['driver_order']),
                    'Unproved absorbing comparison at this root')
            yield 'driver-order-root',index,(),None
            continue
        if key in ((0x76c890220,0x704000220),(0x6e2918420,0x682008020)):
            if key==(0x76c890220,0x704000220):
                from extended_five_supports import excludes_root
                root_method='five-extension-root'
            else:
                from shifted_input_faces import excludes_root
                root_method='shifted-input-root'
            physical=fast.active_record(tuple(bits(root[0])),root)
            require(physical is not None,'Contradictory physical root')
            if excludes_root(key,physical):
                require(not branch['cuts'],'Analytically infeasible root must have no selector cuts')
                yield root_method,index,(),None
                continue
        cuts=[]
        for cut in branch['cuts']:
            require(type(cut) is dict and set(cut)=={'supports','method'},'Unexpected fixed-support fields')
            require(type(cut['supports']) is list and type(cut['method']) is str,'Malformed fixed-support cut')
            active=tuple(cut['supports']);method=cut['method']
            limit = 8 if method=='minimal-distinct' else 6
            require(active and len(active)<=limit and all(type(s) is int for s in active)
                    and active==tuple(sorted(set(active))) and set(active)<=set(vertices)
                    and active not in cuts,'Invalid or duplicate fixed-support exclusion')
            if method=='four-support':
                require(four_support_excludes(key,active),'Unproved four-support exclusion')
                query=None
            elif method=='five-support':
                inferred=fast.active_record(active,root)
                require(inferred is not None and five_support_excludes(key,active,inferred),
                        'Unproved five-support exclusion')
                query=None
            elif method in ('five-extension','four-gain-six'):
                inferred=fast.active_record(active,root)
                require(inferred is not None,'Contradictory analytic extension selector')
                if method=='five-extension':
                    from extended_five_supports import excludes as extended_excludes
                else:
                    from extended_four_supports import excludes as extended_excludes
                require(extended_excludes(key,active,inferred),'Unproved analytic extension exclusion')
                query=None
            elif method=='fast':
                require(fast.excludes(active,root),'Invalid combinatorial exclusion')
                query=None
            elif method in ('b01-pooled','b01-y'):
                from b01_pooled import excludes as pooled_excludes
                require(pooled_excludes(key,active,root,fast,y_input=method=='b01-y'),'Unproved B01 pooled selection')
                query=None
            elif method=='five-support-row-reduction':
                from five_support_row_reduction import excludes as row_reduction_excludes
                inferred=fast.active_record(active,root)
                require(inferred is not None and row_reduction_excludes(key,active,inferred),
                        'Unproved five-support row reduction')
                query=None
            elif method in MINIMAL_EXCLUSIONS:
                inferred = fast.active_record(active, root)
                require(inferred is not None and MINIMAL_EXCLUSIONS[method](key, active, inferred),
                        'Unproved deletion-minimal exclusion')
                query = None
            elif method in DOWNWARD_EXCLUSIONS:
                inferred=fast.active_record(active,root)
                require(inferred is not None and DOWNWARD_EXCLUSIONS[method](key,active,inferred),
                        'Unproved downward-cube exclusion')
                query=None
            elif method in ('bulk-distinct-four','bulk-distinct','bulk-averaged4e','six-gain-three','shifted-input-five','negative-input-five','positive-five','gain-four','row-five-direct','distinct-five','correlated-rectangle','physical-rectangle','coupled-source','joint-input-rectangle','coupled-extension','two-gap','coupled57','coupled-t','two-gap-positive-source','row-one-extension','two-gap-feedback','profile-b','profile-4e','two-gap-negative-terminal','averaged-extension','two-gap-source-terminal','profile-a','profile-562','extra60-extension','extra60-p-extension','distinct-m-extension','profile-a-uv-extension','profile-a-w-source-pool','profile-a-w-source39','profile-a-uvw-source-pool','profile-a-uvw-source39','profile-a-uvw-source35','row-five','nested-population'):
                inferred=fast.active_record(active,root)
                require(inferred is not None,'Contradictory additional five-support selector')
                if method=='bulk-distinct-four':
                    from bulk_distinct_four import excludes as additional_excludes
                elif method=='bulk-distinct':
                    from bulk_optional import excludes_distinct as additional_excludes
                elif method=='bulk-averaged4e':
                    from bulk_optional import excludes_averaged4e as additional_excludes
                elif method=='six-gain-three':
                    from six_gain_three_supports import excludes as additional_excludes
                elif method=='shifted-input-five':
                    from shifted_input_supports import excludes as additional_excludes
                elif method=='positive-five':
                    from positive_input_supports import excludes as additional_excludes
                elif method=='gain-four':
                    from gain_four_supports import excludes as additional_excludes
                elif method=='row-five':
                    from row_five_supports import excludes as additional_excludes
                elif method=='nested-population':
                    from nested_population import excludes as additional_excludes
                elif method=='extra60-extension':
                    from extra60_extension import excludes as additional_excludes
                elif method=='extra60-p-extension':
                    from extra60_p_extension import excludes as additional_excludes
                elif method=='distinct-m-extension':
                    from distinct_m_extension import excludes as additional_excludes
                elif method=='profile-562':
                    from profile_562 import excludes as additional_excludes
                elif method=='profile-a':
                    from profile_a import excludes as additional_excludes
                elif method=='profile-a-w-source-pool':
                    from profile_a_w_sources import excludes as additional_excludes
                elif method=='profile-a-w-source39':
                    from profile_a_w_source39 import excludes as additional_excludes
                elif method=='profile-a-uvw-source-pool':
                    from profile_a_uvw_sources import excludes as additional_excludes
                elif method=='profile-a-uvw-source39':
                    from profile_a_uvw_source39 import excludes as additional_excludes
                elif method=='profile-a-uvw-source35':
                    from profile_a_uvw_source35 import excludes as additional_excludes
                elif method=='profile-a-uv-extension':
                    from profile_a_uv_extension import excludes as additional_excludes
                elif method=='two-gap-source-terminal':
                    from two_gap_source_terminal import excludes as additional_excludes
                elif method=='averaged-extension':
                    from averaged_extension import excludes as additional_excludes
                elif method=='two-gap-negative-terminal':
                    from two_gap_terminal import excludes as additional_excludes
                elif method=='profile-4e':
                    from profile_4e import excludes as additional_excludes
                elif method=='profile-b':
                    from profile_b import excludes as additional_excludes
                elif method=='two-gap-feedback':
                    from two_gap_feedback import excludes as additional_excludes
                elif method=='row-one-extension':
                    from row_one_extension import excludes as additional_excludes
                elif method=='two-gap-positive-source':
                    from two_gap_positive_source import excludes as additional_excludes
                elif method=='coupled-t':
                    from coupled_t import excludes as additional_excludes
                elif method=='coupled57':
                    from coupled57 import excludes as additional_excludes
                elif method=='two-gap':
                    from two_gap_supports import excludes as additional_excludes
                elif method=='coupled-extension':
                    from coupled_extension import excludes as additional_excludes
                elif method=='joint-input-rectangle':
                    from joint_mn_certificate import excludes as additional_excludes
                elif method=='coupled-source':
                    from coupled_sources import excludes as additional_excludes
                elif method=='physical-rectangle':
                    from physical_rectangle_supports import excludes as additional_excludes
                elif method=='correlated-rectangle':
                    from correlated_rectangle_supports import excludes as additional_excludes
                elif method=='distinct-five':
                    from distinct_certificate import excludes as additional_excludes
                elif method=='row-five-direct':
                    from row_five_general import excludes as additional_excludes
                else:
                    from negative_input_supports import excludes as additional_excludes
                require(additional_excludes(key,active,inferred),'Unproved additional five-support exclusion')
                query=None
            else:
                inferred=fast.active_record(active,root)
                require(inferred is not None,'Redundant cut on contradictory signs')
                if method=='nested-balance':
                    from nested_balance import balance_query
                    query=balance_query(pattern,active,inferred)
                elif method in ('columns','moments','ratios','midpoints'):
                    query=fixed_query(pattern,active,inferred,columns=method!='moments',
                                      ratios=method in ('ratios','midpoints'),midpoints=method=='midpoints')
                elif method=='size':
                    query=size_biased_query(pattern,active,inferred)
                elif method in ('chart','principal'):
                    query=chart_query(pattern,active,inferred,principal=method=='principal')
                elif method in ('generic-chart','generic-columns','generic-ratios'):
                    augmented,_=generic_forced_scope(pattern,active,inferred)
                    query=(chart_query(pattern,active,augmented) if method=='generic-chart'
                           else fixed_query(pattern,active,augmented,ratios=method=='generic-ratios'))
                else:
                    raise ValueError('Unknown method '+method)
            cuts.append(active)
            yield method,index,active,query
        if key in H14_KEYS or key in DISTINCT_KEYS or key in DOWNWARD_TERMINAL_KEYS or key in DOWNWARD_COUPLED_KEYS or key in ((11941282592, 9663775232), (12444599072, 9663775232), (21098759456, 18253710336), (23145257488, 563087360), (24893358864, 151159296), (24893621008, 151159296), (27432749328, 553814016)):
            for size in range(1,len(vertices)+1):
                for selected in combinations(vertices,size):
                    require(fast.excludes(selected,root) or selected in cuts,
                            'Uncovered finite selection: '+str((key,index,selected)))
            yield 'finite-grouped',index,(),None
        elif key == (0x66a903320,0x268000300):
            for size in range(1,len(vertices)+1):
                for selected in combinations(vertices,size):
                    require(fast.excludes(selected,root) or selected in cuts,
                            'Uncovered w-only finite selection: '+str((index,selected)))
            yield 'finite-grouped',index,(),None
        elif key in ((0x3639b0520,0x140900500),(0x663d12160,0x440c12000),(0x5698f2620,0x440030600)):
            for size in range(1,len(vertices)+1):
                for selected in combinations(vertices,size):
                    require(fast.excludes(selected,root) or selected in cuts,
                            'Uncovered optional-family finite selection: '+str((key,index,selected)))
            yield 'finite-grouped',index,(),None
        else:
            yield 'grouped',index,(),grouped_query(pattern,vertices,root,cuts)


def index_receipts(rows):
    receipts = {}
    for row in rows:
        validate_receipt(row)
        tag = (int(row['support_hex'], 16), int(row['negative_hex'], 16),
               row['root'], row['method'], tuple(row['supports']))
        require(tag not in receipts, 'Duplicate assertion receipt')
        receipts[tag] = row
    return receipts


def replay_pattern(key, field, manifest, receipts, solve):
    """Consume each regenerated obligation exactly once from the receipt index."""
    counts = Counter()
    for method, index, active, query in obligations(key, field, manifest):
        tag = (*key, index, method, active)
        require(tag in receipts, f'Missing assertion receipt: {tag}')
        receipt = receipts.pop(tag)
        digest = hashlib.sha256(query.encode()).hexdigest() if query is not None else None
        require(receipt['sha256'] == digest, f'Regenerated formula hash differs: {tag}')
        if query is None:
            require(receipt['indices'] is None, 'Unused structural assertion subset')
        else:
            # Removing assertions weakens the formula, so UNSAT still suffices.
            smaller = query if receipt['indices'] is None else assertion_subset(query, receipt)
            answers = solve(smaller)
            require(answers == ('unsat', 'unsat'), f'Failed proof replay: {tag}, {answers}')
        counts[method] += 1
    return counts


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--z3',required=True)
    parser.add_argument('--scope-command',nargs='+',required=True)
    parser.add_argument('--seconds',type=int,default=120)
    parser.add_argument('--package',choices=('eleven','extended','twelve','nested','minimal','cube','frontier','driver','b01'),default='eleven')
    args=parser.parse_args()
    verify_four_supports()
    verify_five_supports()
    if args.package=='extended':
        from extended_five_supports import verify_five_supports as verify_extended_five
        from extended_four_supports import verify as verify_extended_four
        from check_generic_forcing import verify_generic_forcing
        verify_extended_five();verify_extended_four();verify_generic_forcing()
    elif args.package=='twelve':
        from six_gain_three_supports import verify_five_supports as verify_six_gain_three
        from shifted_input_supports import verify as verify_shifted_input
        from negative_input_supports import verify as verify_negative_input
        from positive_input_supports import verify as verify_positive_input
        from gain_four_supports import verify as verify_gain_four
        from check_generic_forcing import verify_generic_forcing
        verify_six_gain_three();verify_shifted_input();verify_negative_input();verify_generic_forcing()
        verify_positive_input();verify_gain_four()
    elif args.package in ('minimal', 'cube', 'frontier', 'driver', 'b01'):
        from check_generic_forcing import verify_generic_forcing
        verify_generic_forcing()
    elif args.package=='nested':
        from nested_population import verify as verify_nested
        verify_nested()
    if args.package=='b01':
        from b01_pooled import check_guards as check_b01_guards
        check_b01_guards()
    if args.package=='frontier':
        from five_support_row_reduction import check_guards
        check_guards()
    if args.package=='cube':
        from check_nested_balance import verify_nested_balance
        verify_nested_balance()
    prefix=args.package+'-mixture'
    with (HERE/(prefix+'s.tsv')).open() as stream:
        reader=csv.DictReader(stream,delimiter='\t')
        require(reader.fieldnames==['support_hex','negative_hex'],'Unexpected certificate table headers')
        keys=[(int(row['support_hex'],16),int(row['negative_hex'],16)) for row in reader]
    require(keys and keys==sorted(set(keys)),'Expected distinct sorted certificate keys')
    manifests=[json.loads(line) for line in (HERE/(prefix+'-proofs.jsonl')).read_text().splitlines()]
    require([(int(r['support_hex'],16),int(r['negative_hex'],16)) for r in manifests]==keys,
            'Certificate table and proof manifest differ')
    receipts=index_receipts(json.loads(line) for line in (HERE/(prefix+'-assertions.jsonl')).read_text().splitlines())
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
    def solve(query):
        return z3_answer(args.z3,query,args.seconds),cvc5_answer(query,args.seconds)
    for key,manifest,record in zip(keys,manifests,rows):
        counts.update(replay_pattern(key,record['cycle_support_masks'],manifest,receipts,solve))
        print(f'{key[0]:x}:{key[1]:x} verified',flush=True)
    require(not receipts,'Extraneous assertion receipts')
    print(f'Verified {len(keys)} patterns, {sum(counts.values())} obligations {dict(sorted(counts.items()))}, and all three controls.')


if __name__=='__main__':
    main()
