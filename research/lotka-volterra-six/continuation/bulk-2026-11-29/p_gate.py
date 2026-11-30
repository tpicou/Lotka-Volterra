"""Exact literal bindings for the two optional local theorems. Coverage is separate."""
from pathlib import Path
from functools import lru_cache
from itertools import permutations, combinations
import sys

HERE=Path(__file__).resolve().parent
PUBLIC=HERE.parents[1]
sys.path.insert(0,str(PUBLIC))
from anchored_graph import canonical_masks
from check_scoped_portfolios import pattern_from_masks

SOURCE_OPTIONS=tuple(sorted(set(s for allowed in ((37,39,45),(37,39,53))
    for n in range(1,4) for s in combinations(allowed,n))))
FAMILIES=frozenset(tuple(sorted((*s,43,58,*t))) for s in SOURCE_OPTIONS
    for n in range(1,4) for t in combinations((28,29,60),n))
BASES={
 'averaged4e': ('-0+00-/0-000+/00--+0/0++-00/0-0---/+000+-',((0,4),(1,2),(5,2))),
 'distinct': ('-+000-/0-00+0/00-0++/00--0-/0--+-0/+00+0-',((0,3),(0,4),(2,1),(5,1)))
}
GAINS=((26,0),(26,5),(28,0),(28,1),(37,3),(44,4),(51,2))

@lru_cache(None)
def bindings(family):
    base,optional=BASES[family];result={}
    for bits in range(1 << len(optional)):
        rows=[list(r) for r in base.split('/')]
        for idx,(i,j) in enumerate(optional):
            if bits>>idx&1:rows[i][j]='+'
        rows=[''.join(r) for r in rows];key=canonical_masks(rows)
        target=pattern_from_masks(*key).split('/')
        pp=[p for p in permutations(range(6)) if all(rows[i][j]==target[p[i]][p[j]]
                                                 for i in range(6) for j in range(6))]
        if len(pp)!=1 or key in result:raise ValueError('Nonunique optional binding')
        result[key]=(pp[0],bits,'/'.join(rows))
    return result

def eligible(family,key,active,record):
    if family not in BASES or type(key) is not tuple or len(key)!=2 or any(type(v)is not int for v in key):return False
    if key not in bindings(family):return False
    if type(active) not in (list,tuple) or not active or any(type(s)is not int or not 1<=s<63 for s in active):return False
    if tuple(active)!=tuple(sorted(set(active))):return False
    if type(record) not in (list,tuple) or len(record)!=3:return False
    scope,hi,lo=record
    if type(scope)is not int or not 0<=scope<2**63:return False
    if any(type(a)not in (list,tuple) or len(a)!=6 for a in (hi,lo)):return False
    if any(type(v)is not int or not 0<=v<2**64 for a in (hi,lo) for v in a):return False
    if any(a&b for a,b in zip(hi,lo)):return False
    if any(not scope>>s&1 for s in active):return False
    if any(not hi[i]>>(s^(1<<i))&1 for s in active for i in range(6) if s>>i&1):return False
    perm=bindings(family)[key][0];inverse={v:i for i,v in enumerate(perm)}
    ds=tuple(sorted(sum(1<<inverse[i] for i in range(6) if s>>i&1) for s in active))
    if family=='averaged4e':return ds in FAMILIES
    if ds!=(26,28,37,44,51):return False
    return all(hi[perm[i]]>>sum(1<<perm[j] for j in range(6) if s>>j&1)&1 for s,i in GAINS)

def mapped(family,key,faces):
    p=bindings(family)[key][0]
    return tuple(sorted(sum(1<<p[i] for i in range(6) if s>>i&1) for s in faces))

def guard_controls():
    accepted=rejected=0
    for family in BASES:
        shapes=FAMILIES if family=='averaged4e' else ((26,28,37,44,51),)
        for key,(perm,_,_) in bindings(family).items():
            for ds in shapes:
                active=mapped(family,key,ds);hi=[0]*6;lo=[0]*6;scope=sum(1<<s for s in active)
                for s in active:
                    for i in range(6):
                        if s>>i&1:hi[i]|=1<<(s^(1<<i))
                if family=='distinct':
                    for s,i in GAINS:
                        cs=sum(1<<perm[j] for j in range(6) if s>>j&1);hi[perm[i]]|=1<<cs
                record=(scope,tuple(hi),tuple(lo))
                if not eligible(family,key,active,record):raise ValueError('Valid local guard rejected')
                accepted+=1
                bads=[(key,active,(0,hi,lo)),(key,active,(scope,hi[:5],lo)),
                      (key,active+(active[-1],),record),((True,key[1]),active,record),
                      ((0,0),active,record),(key,tuple(reversed(active)),record)]
                for s in active:
                    for i in range(6):
                        if s>>i&1:
                            bad=list(hi);bad[i]&=~(1<<(s^(1<<i)));bads.append((key,active,(scope,bad,lo)))
                if family=='distinct':
                    for s,i in GAINS:
                        cs=sum(1<<perm[j] for j in range(6) if s>>j&1)
                        bad=list(hi);bad[perm[i]]&=~(1<<cs);bads.append((key,active,(scope,bad,lo)))
                for k,a,r in bads:
                    if eligible(family,k,a,r):raise ValueError('Malformed local guard accepted')
                    rejected+=1
    return dict(accepted=accepted,rejected=rejected)

if __name__=='__main__':print(guard_controls())
