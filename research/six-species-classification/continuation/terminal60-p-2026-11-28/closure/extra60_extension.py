"""Private exact gate for two p>0 extra60 profiles; complete replay/review is separate.

The old 49 local families and 28 new families are accepted for these two
canonical keys only. This gate alone is never a whole-class certificate.
"""
from pathlib import Path
from functools import lru_cache
from itertools import combinations
import hashlib, json, runpy, sys
HERE=Path(__file__).resolve().parent; PUBLIC=HERE.parents[2]
sys.path.insert(0,str(PUBLIC))
import averaged_extension as original
from anchored_graph import canonical_masks
from check_scoped_portfolios import pattern_from_masks
KEYS=((int('663d12160',16),int('63802000',16)),(int('763d12160',16),int('63802000',16)))
SOURCE=(7,15,23); EXTRA_TERMINAL=(44,46,60); FIXED=(27,57)
EXTRA_FAMILIES=tuple(sorted(tuple(sorted((*ss,*tt,*FIXED)))
    for ns in range(1,4) for ss in combinations(SOURCE,ns)
    for nt in range(1,4) for tt in combinations(EXTRA_TERMINAL,nt)))
COMMON_FAMILIES=tuple(sorted(set(original.COMMON_FAMILIES)|set(EXTRA_FAMILIES)))
def require(ok,label):
    if not ok:raise ValueError(label)
@lru_cache(None)
def bindings():
    require(len(COMMON_FAMILIES)==77 and len(set(EXTRA_FAMILIES)-set(original.COMMON_FAMILIES))==28,'Family count')
    out={}
    for key in KEYS:
        spec=original.bindings()[key]
        require(spec['m'] and spec['p'],'Optional coefficient mismatch')
        require(spec['n']==(key==KEYS[1]),'n coefficient mismatch')
        literal=['---000','0-++0+','+0-'+('+' if spec['n'] else '0')+'0+','0-0-+-','+-0--0','000+0-']
        require('/'.join(literal)==spec['profile'],'Literal matrix mismatch')
        require(canonical_masks(literal)==key,'Canonical key mismatch')
        perm=tuple(spec['profile_to_canonical']);target=pattern_from_masks(*key).split('/')
        require(perm==(1,4,2,5,0,3),'Unexpected canonical permutation')
        require(all(literal[i][j]==target[perm[i]][perm[j]] for i in range(6) for j in range(6)),'Matrix relabel mismatch')
        def moved(s):return sum(1<<perm[i] for i in range(6) if s>>i&1)
        out[key]=dict(m=spec['m'],n=spec['n'],p=spec['p'],profile='/'.join(literal),pattern='/'.join(target),profile_to_canonical=perm,
            displayed_to_canonical={s:moved(s) for s in sorted(set(sum((list(f) for f in COMMON_FAMILIES),[])))},
            families=tuple(sorted(tuple(sorted(moved(s) for s in f)) for f in COMMON_FAMILIES)))
    return out
@lru_cache(maxsize=1)
def verify():
    old=original.verify()
    audit=runpy.run_path(str(HERE/'verify_extra_faces.py'))['report']
    require(audit['status']=='PASS' and audit['exact_identities']==117,'Literal extra60 audit failed')
    require(tuple(map(tuple,audit['all_both_product_families']))==EXTRA_FAMILIES,'Audited theorem-family mismatch')
    require(all(c['rejected'] for c in audit['negative_controls']),'Corrupted identity accepted')
    return dict(status='PASS',old_exact_identities=old['exact_identities'],extra_exact_identities=audit['exact_identities'],
        local_families_per_profile=len(COMMON_FAMILIES),additional_families_per_profile=28,
        cases=[dict(key=f'{a:x}:{b:x}',**v) for (a,b),v in bindings().items()],
        scope='Local theorem and literal identities only; complete class coverage is separate.',
        sources={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in (Path(__file__),HERE/'verify_extra_faces.py',HERE/'EXTRA60-PROOF.md',HERE/'AVERAGED-EXTENSION.md',PUBLIC/'averaged_extension.py')})
def eligible(key,active,record):
    if type(key)is not tuple or len(key)!=2 or any(type(v)is not int for v in key) or key not in bindings():return False
    if type(active)not in (tuple,list) or any(type(v)is not int for v in active) or tuple(active)not in bindings()[key]['families']:return False
    if type(record)not in (tuple,list) or len(record)!=3:return False
    scope,hi,lo=record
    if type(scope)is not int or not 0<=scope<1<<64:return False
    if any(type(z)not in (tuple,list) or len(z)!=6 for z in (hi,lo)):return False
    if any(type(v)is not int or not 0<=v<1<<64 for z in (hi,lo) for v in z):return False
    if any(a&b for a,b in zip(hi,lo)):return False
    if any(not(scope>>s&1) for s in active):return False
    if any(not(hi[i]>>(s^(1<<i))&1) for s in active for i in range(6) if s>>i&1):return False
    return True
def excludes(key,active,record):
    if not eligible(key,active,record):return False
    verify();return True
if __name__=='__main__':
    result=verify();Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n');print('PASS',result['local_families_per_profile'],'families per profile')
