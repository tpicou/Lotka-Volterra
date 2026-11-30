"""Replay complete sign/deletion rules for two 17-arrow graphs.

The rule is the HKS cycle condition followed by avoidance of the established
signed obstruction list.  This program enumerates every unsigned subgraph,
then every admissible signing of each strongly connected component, and checks
the rule against a fresh strong census. Signs between components are counted
exactly as free choices. No representative is classified from a failed search.
"""
import argparse
from collections import Counter
import csv
from functools import lru_cache
from hashlib import sha256
from itertools import permutations, product
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from anchored_graph import canonical_masks
from classify import (MOTIFS, RELAYS, NEW_OBSTRUCTIONS, FAST_OBSTRUCTIONS,
                      TERMINAL_OBSTRUCTIONS, cycles, components as reference_components)

HOSTS = (0x7638b8b14, 0x7638baa14)
CORE = 0x7238b0210
CORE_OBSTRUCTIONS = ((0x320890200,0x890000), (0x320890200,0x200010200),
                     (0x5038a0210,0x100000210))
EXPECTED = {
    CORE: (114943,60,416438),
    HOSTS[0]: (6711898,30126,122398139),
    HOSTS[1]: (8034883,27550,121077730),
    HOSTS[0]&HOSTS[1]: (3083020,12171,39951530),
    0x6a190a830: (118243,248,412950),
}


@lru_cache(None)
def relabellings(n,support):
    edges = tuple((i,j) for i in range(n) for j in range(n) if support >> (6*i+j)&1)
    degree = tuple(49*sum(a==i for a,b in edges)+7*sum(b==i for a,b in edges)+
                   sum(a==i and (b,a) in edges for a,b in edges) for i in range(n))
    groups = [tuple(i for i in range(n) if degree[i]==d) for d in sorted(set(degree))]
    choices=[]
    start=0
    for group in groups:
        choices.append(tuple(permutations(range(start,start+len(group)))))
        start+=len(group)
    result=[]
    for selection in product(*choices):
        perm={i:j for group,targets in zip(groups,selection) for i,j in zip(group,targets)}
        result.append(tuple((1 << (6*i+j),1 << (6*perm[i]+perm[j])) for i,j in edges))
    return tuple(result)


def canonical_fast(n,support,negative=0):
    return min((sum(new for old,new in relabelling),
                sum(new for old,new in relabelling if negative & old))
               for relabelling in relabellings(n,support))


def pattern(n, support, negative=0):
    return tuple(''.join('-' if i == j or negative >> (6*j+i)&1 else
                         '+' if support >> (6*j+i)&1 else '0'
                         for j in range(n)) for i in range(n))


def components(n, support):
    """Transitive closure supplies a second SCC implementation for this replay."""
    reach = [(support >> (6*i)) & ((1 << n)-1) | 1 << i for i in range(n)]
    for k in range(n):
        for i in range(n):
            if reach[i] >> k & 1:
                reach[i] |= reach[k]
    unseen = (1 << n)-1
    while unseen:
        i = (unseen & -unseen).bit_length()-1
        block = tuple(j for j in range(n) if unseen >> j & 1 and
                      reach[i] >> j & 1 and reach[j] >> i & 1)
        unseen &= ~sum(1 << j for j in block)
        yield block


def induced(n, support, block):
    return sum(1 << (6*a+b) for a,i in enumerate(block)
               for b,j in enumerate(block) if support >> (6*i+j)&1)


def signings(support, cycle_masks):
    """All Boolean solutions to exactly one inhibitory edge on every cycle."""
    def visit(positive, negative):
        while True:
            previous = positive | negative
            for cycle in cycle_masks:
                occupied = cycle & negative
                if occupied.bit_count() > 1:
                    return
                undecided = cycle & ~(positive | negative)
                if occupied:
                    positive |= undecided
                elif not undecided:
                    return
                elif undecided & (undecided-1) == 0:
                    negative |= undecided
            if previous == positive | negative:
                break
        missing = support & ~(positive | negative)
        if not missing:
            yield negative
            return
        edge = max((1 << i for i in range(support.bit_length()) if missing >> i & 1),
                   key=lambda bit: sum(bool(bit & c) for c in cycle_masks))
        yield from visit(positive | edge, negative)
        yield from visit(positive, negative | edge)
    yield from visit(0, 0)


def self_check():
    """Compare search, SCC and canonicalization against independent small enumerations."""
    edges=tuple(1 << (6*i+j) for i in range(3) for j in range(3) if i!=j)
    for mask in range(1 << len(edges)):
        support=sum(e for i,e in enumerate(edges) if mask >> i & 1)
        rows=pattern(3,support)
        if set(components(3,support)) != set(tuple(sorted(c)) for c in reference_components(rows)):
            raise ValueError('SCC control failed')
        masks=tuple(sum(1 << (6*a+b) for a,b in zip(p,p[1:]+p[:1]))
                    for p,_ in cycles(rows,range(3)))
        expected=set()
        negative=support
        while True:
            if all((negative & c).bit_count()==1 for c in masks):
                expected.add(negative)
            if canonical_fast(3,support,negative) != canonical_masks(pattern(3,support,negative)):
                raise ValueError('Canonicalization control failed')
            if negative==0:
                break
            negative=(negative-1)&support
        answers=list(signings(support,masks))
        if len(answers)!=len(set(answers)) or set(answers)!=expected:
            raise ValueError('Exact-one search control failed')


class Replay:
    def __init__(self, strong):
        with strong.open(encoding='utf-8-sig', newline='') as f:
            self.flags = {(int(r['n']), int(r['support_hex'],16), int(r['negative_hex'],16)):
                          int(r['certificate_mask']) for r in csv.DictReader(f,delimiter='\t')}
        self.obstructions = [*MOTIFS, *RELAYS.values(), *NEW_OBSTRUCTIONS.values(),
                             *FAST_OBSTRUCTIONS.values(), *TERMINAL_OBSTRUCTIONS.values()]
        for matrix in self.obstructions:
            rows=matrix.split('/')
            support=sum(1 << (6*j+i) for i,row in enumerate(rows) for j,s in enumerate(row)
                        if i!=j and s!='0')
            if len(tuple(components(len(rows),support))) != 1:
                raise ValueError('An obstruction crosses strongly connected components')
        self.checked = Counter()
        self.canonical_checked = set()

    @lru_cache(None)
    def all_placements(self, n):
        result = set()
        for matrix in self.obstructions:
            rows = matrix.split('/')
            if len(rows) > n:
                continue
            edges = [(j,i,s) for i,row in enumerate(rows) for j,s in enumerate(row)
                     if i != j and s != '0']
            for order in permutations(range(n), len(rows)):
                present = sum(1 << (6*order[j]+order[i]) for j,i,_ in edges)
                negative = sum(1 << (6*order[j]+order[i]) for j,i,s in edges if s == '-')
                result.add((present,negative))
        return tuple(result)

    def placements(self,n,support):
        return tuple((p,q) for p,q in self.all_placements(n) if support & p == p)

    def core_structure(self):
        expected=((0,4),(1,3),(2,5),(3,5),(4,5),(2,4,5),(1,3,5,4),(1,3,5,2,4))
        masks=lambda paths: {sum(1 << (6*a+b) for a,b in zip(p,p[1:]+p[:1])) for p in paths}
        if masks(p for p,_ in cycles(pattern(6,CORE),range(6))) != masks(expected):
            raise ValueError('The stated eight-cycle list is not complete')
        if set(self.placements(6,CORE)) != set(CORE_OBSTRUCTIONS):
            raise ValueError('The stated three obstruction placements are not complete')

    @lru_cache(None)
    def strong_counts(self, n, support):
        if n == 1:
            return (1,1)
        rows = pattern(n,support)
        cycle_masks = tuple(sum(1 << (6*a+b) for a,b in zip(p,p[1:]+p[:1]))
                            for p,_ in cycles(rows,range(n)))
        placements = self.placements(n,support)
        admissible = positive = 0
        for negative in signings(support,cycle_masks):
            key = (n,*canonical_fast(n,support,negative))
            if key[1:] != canonical_masks(pattern(n,support,negative)):
                raise ValueError(f'Canonicalizers disagree on {(n,support,negative)}')
            actual = self.flags[key]
            if actual == 0:
                raise ValueError(f'Unresolved component {key} in a claimed closed family')
            predicted = not any(negative & p == q for p,q in placements)
            if predicted != (actual == 8):
                raise ValueError(f'Obstruction rule and census disagree on {key}')
            admissible += 1
            positive += predicted
            self.canonical_checked.add(key)
        self.checked[n] += 1
        return admissible,positive

    @lru_cache(None)
    def canonical_support(self,n,support):
        return canonical_fast(n,support)[0]

    def run(self,host):
        edges = tuple(1 << i for i in range(36) if host >> i & 1)
        subgraphs = [0] * (1 << len(edges))
        admissible = positive = 0
        for mask in range(1 << len(edges)):
            if mask:
                low = mask & -mask
                subgraphs[mask] = subgraphs[mask-low] | edges[low.bit_length()-1]
            support = subgraphs[mask]
            a = p = 1
            internal = 0
            for block in components(6,support):
                sub = induced(6,support,block)
                internal += sub.bit_count()
                canon = self.canonical_support(len(block),sub)
                aa,pp = self.strong_counts(len(block),canon)
                a *= aa
                p *= pp
            free = 1 << (support.bit_count()-internal)
            admissible += a*free
            positive += p*free
        result = dict(host=f'{host:x}',arrows=len(edges),assignments=3**len(edges),
                      permanent=positive,admissible_failure=admissible-positive,
                      cycle_failure=3**len(edges)-admissible)
        if host in EXPECTED and tuple(result[k] for k in
                ('permanent','admissible_failure','cycle_failure')) != EXPECTED[host]:
            raise ValueError(f'Counts changed: {result}')
        print(json.dumps(result),flush=True)
        return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--strong',required=True,type=Path)
    parser.add_argument('--host',action='append',help='Unsigned source-major mask, hexadecimal')
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    self_check()
    replay=Replay(args.strong)
    replay.core_structure()
    hosts=tuple(int(h,16) for h in args.host) if args.host else (CORE,*HOSTS,HOSTS[0]&HOSTS[1])
    results=[replay.run(h) for h in hosts]
    report=dict(families=results,distinct_canonical_components=len(replay.canonical_checked),
                unsigned_strong_components=dict(replay.checked),
                strong_sha256=sha256(args.strong.read_bytes()).hexdigest(),
                checker_sha256=sha256(Path(__file__).read_bytes()).hexdigest())
    if not args.host:
        report['union_in_fixed_labels']={field:results[1][field]+results[2][field]-results[3][field]
            for field in ('assignments','permanent','admissible_failure','cycle_failure')}
    print(json.dumps(report),flush=True)
    if args.output:
        args.output.write_text(json.dumps(report,indent=2)+'\n',encoding='ascii')


if __name__ == '__main__':
    main()
