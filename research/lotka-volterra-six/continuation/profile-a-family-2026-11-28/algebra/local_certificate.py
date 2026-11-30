"""Strict local u/v Profile A gate; no w-positive pattern or class verdict."""
from pathlib import Path
from functools import lru_cache
from itertools import permutations, combinations
import hashlib
import importlib.util
import json
import sys

HERE=Path(__file__).resolve().parent
PUBLIC=HERE.parents[2]
sys.path.insert(0,str(PUBLIC))
from anchored_graph import canonical_masks
from check_scoped_portfolios import pattern_from_masks

KEYS=((0x1e9530a20,0x140500800),(0x4e5509a20,0x440500800),(0x2e5c58920,0x240018800))
OPTIONALS=((True,False),(False,True),(True,True))
PERMS=((5,0,4,3,1,2),(5,0,2,3,1,4),(5,0,4,2,1,3))
SOURCE=(7,15,23);FIXED=(27,57);TERMINAL=(44,45,46)
DISPLAY_FAMILIES=tuple(sorted(tuple(sorted((*ss,*FIXED,*tt)))
 for ns in range(1,4) for ss in combinations(SOURCE,ns)
 for nt in range(1,4) for tt in combinations(TERMINAL,nt)))
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()


def require(ok,label):
    if not ok:raise ValueError(label)


@lru_cache(None)
def bindings():
    out={}
    require(len(DISPLAY_FAMILIES)==49,'Wrong family count')
    for key,(u,v),expected in zip(KEYS,OPTIONALS,PERMS):
        literal=['-+'+('+' if u else '0')+'0-+','--+00'+('+' if v else '0'),
                 '00--0+','00+-+0','+000-0','-00-0-']
        require(canonical_masks(literal)==key,'Canonical sign key mismatch')
        target=pattern_from_masks(*key).split('/')
        matches=[p for p in permutations(range(6)) if all(literal[i][j]==target[p[i]][p[j]]
                 for i in range(6) for j in range(6))]
        require(matches==[expected],'Literal relabel mismatch or ambiguity')
        def moved(s):return sum(1<<expected[i] for i in range(6) if s>>i&1)
        out[key]=dict(u=u,v=v,w=False,profile='/'.join(literal),pattern='/'.join(target),
            profile_to_canonical=expected,
            displayed_to_canonical={s:moved(s) for s in sorted(set((*SOURCE,*FIXED,*TERMINAL)))},
            families=tuple(sorted(tuple(sorted(moved(s) for s in family)) for family in DISPLAY_FAMILIES)))
    return out


@lru_cache(maxsize=1)
def verify():
    spec=importlib.util.spec_from_file_location('profile_a_uv_literal_audit',HERE/'verify_uv.py')
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    result=module.audit()
    require(result['status']=='PASS' and result['local_families']==49,'Literal audit failed')
    saved=json.loads((HERE/'uv-verification.json').read_text(encoding='utf-8'))
    require(saved['status']=='PASS' and saved['exact_identities']==result['exact_identities'],'Saved audit mismatch')
    for p,h in saved['source_sha256'].items():require(sha(PUBLIC.parents[1]/p)==h,'Stale literal proof/audit source: '+p)
    sources=[Path(__file__),HERE/'PROOF.md',HERE/'PROOF-UV.md',HERE/'verify_uv.py',HERE/'uv-verification.json',
             PUBLIC/'anchored_graph.py',PUBLIC/'check_scoped_portfolios.py']
    return dict(status='PASS',exact_identities=result['exact_identities'],local_families_per_key=49,
                cases=[dict(key=f'{key[0]:x}:{key[1]:x}',**record) for key,record in bindings().items()],
                additional_invasion_guards=[],theta_guard='Not assumed; derived from saturation',
                source_sha256={str(p):sha(p) for p in sources},
                scope='Literal local theorem and strict applicability only; complete class coverage is separate.')


def eligible(key,active,record):
    if type(key)is not tuple or len(key)!=2 or any(type(z)is not int for z in key) or key not in KEYS:return False
    if type(active)not in (tuple,list) or any(type(s)is not int for s in active):return False
    if tuple(active)not in bindings()[key]['families']:return False
    if type(record)not in (tuple,list) or len(record)!=3:return False
    scope,hi,lo=record
    if type(scope)is not int or not 0<=scope<1<<64:return False
    if any(type(z)not in (tuple,list) or len(z)!=6 for z in (hi,lo)):return False
    if any(type(z)is not int or not 0<=z<1<<64 for signs in (hi,lo) for z in signs):return False
    if any(h&l for h,l in zip(hi,lo)):return False
    if any(not(scope>>s&1) for s in active):return False
    if any(not(hi[i]>>(s^(1<<i))&1) for s in active for i in range(6) if s>>i&1):return False
    return True


def excludes(key,active,record):
    if not eligible(key,active,record):return False
    verify()
    return True


if __name__=='__main__':
    target=HERE/'local-verification.json'
    target.write_text(json.dumps(dict(status='RUNNING'))+'\n',encoding='utf-8')
    try:
        report=verify();target.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
        print(json.dumps(dict(status='PASS',keys=len(KEYS),identities=report['exact_identities'],families=49)),flush=True)
    except BaseException as exc:
        target.write_text(json.dumps(dict(status='FAIL',error=str(exc)))+'\n',encoding='utf-8');raise
