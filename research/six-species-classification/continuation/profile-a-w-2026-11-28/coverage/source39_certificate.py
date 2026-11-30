"""Strict three-family w-only source23/39 gate; never a class verdict.

Eligibility is literal/resident-only. Exclusion additionally requires the
current exact proof audit and an independent source-bound PASS review.
"""
from pathlib import Path
from functools import lru_cache
from itertools import permutations,combinations
import hashlib,importlib.util,json,sys
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
WORK=HERE.parent;PUBLIC=HERE.parents[2];REPO=HERE.parents[4]
ALGEBRA=WORK/'algebra/source39'
REVIEW=WORK/'reviews/source39-independent-review.json'
sys.path.insert(0,str(PUBLIC))
from anchored_graph import canonical_masks
from check_scoped_portfolios import pattern_from_masks
METHOD='profile-a-w-source39'
KEYS=((0x66a903320,0x268000300),)
PERM=(5,0,2,1,4,3)
DISPLAY_FAMILIES=((23,27,39,44,57),(23,27,39,44,46,57),(23,27,39,45,57))
PROOF_FAMILIES=tuple(tuple(sorted((23,27,39,57,*tt)))
    for size in range(1,4) for tt in combinations((44,45,46),size))
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text(encoding='utf-8'))
def require(ok,why):
    if not ok:raise ValueError(why)
def absolute(p):
    path = Path(p)
    if path.parts[:1] == ('site-packages',):
        _, package, *parts = path.parts
        if package not in ('sympy', 'mpmath'):
            raise ValueError('Unexpected symbolic package: ' + package)
        return Path(importlib.util.find_spec(package).origin).resolve().parent.joinpath(*parts)
    return (REPO / path).resolve()
@lru_cache(None)
def bindings():
    literal=['-+00-+','--+000','00--0+','00+-+0','+000-0','-00---']
    key=KEYS[0];require(canonical_masks(literal)==key,'Wrong w-only literal canonical key')
    target=pattern_from_masks(*key).split('/')
    matches=[p for p in permutations(range(6)) if all(literal[i][j]==target[p[i]][p[j]] for i in range(6) for j in range(6))]
    require(matches==[PERM],'Wrong or nonunique full-matrix permutation')
    def move(face):return sum(1<<PERM[i] for i in range(6) if face>>i&1)
    require(len(set(DISPLAY_FAMILIES))==3 and set(DISPLAY_FAMILIES)<=set(PROOF_FAMILIES),'Wrong local family inventory')
    return {key:dict(u=False,v=False,w=True,strictly_positive_magnitudes=list('abcdefghijkl')+['w'],
        profile='/'.join(literal),pattern='/'.join(target),profile_to_canonical=PERM,
        displayed_to_canonical={s:move(s) for s in sorted({s for family in DISPLAY_FAMILIES for s in family})},
        families=tuple(sorted(tuple(sorted(move(s) for s in family)) for family in DISPLAY_FAMILIES)))}
def eligible(key,active,record):
    if type(key)is not tuple or len(key)!=2 or any(type(x)is not int for x in key) or key not in KEYS:return False
    if type(active)not in (tuple,list) or any(type(x)is not int for x in active):return False
    if tuple(active)not in bindings()[key]['families']:return False
    if type(record)not in (tuple,list) or len(record)!=3:return False
    scope,hi,lo=record
    if type(scope)is not int or not 0<=scope<1<<64:return False
    if any(type(z)not in (tuple,list) or len(z)!=6 for z in (hi,lo)):return False
    if any(type(x)is not int or not 0<=x<1<<64 for words in (hi,lo) for x in words):return False
    if any(h&l for h,l in zip(hi,lo)):return False
    if any(not scope>>s&1 for s in active):return False
    if any(not hi[i]>>(s^(1<<i))&1 for s in active for i in range(6) if s>>i&1):return False
    return True
def verify():
    saved_path=ALGEBRA/'verification.json';saved=read(saved_path)
    require(saved['status']=='PASS' and saved['exact_identities']==152 and saved['class_closure'] is False,'Literal local proof audit incomplete')
    require({tuple(x) for x in saved['displayed_families']}==set(PROOF_FAMILIES),'Literal proof application scope differs')
    for p,h in saved['source_sha256'].items():require(sha(absolute(p))==h,'Changed proof/audit input: '+p)
    independent=read(REVIEW)
    require(independent['status']=='PASS' and independent.get('findings')==[],'Independent local proof review incomplete')
    reviewed={}
    for field in ('source_sha256','bindings'):
        for p,h in independent.get(field,{}).items():
            path=absolute(p);require(sha(path)==h,'Changed independent review input: '+p);reviewed[path]=h
    for p in (ALGEBRA/'PROOF.md',ALGEBRA/'verify.py',saved_path):
        require(reviewed.get(p.resolve())==sha(p),'Independent review does not bind local proof/audit: '+str(p))
    spec=importlib.util.spec_from_file_location('_profile_a_w_source39_literal_audit',ALGEBRA/'verify.py')
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    result=module.audit()
    for field in ('status','scope','displayed_families','exact_identities','identity_labels','positive_polynomial_certificates','rejected_controls','final_gap','faces','class_closure'):
        require(result[field]==saved[field],'Fresh exact audit differs: '+field)
    paths=[Path(__file__),REVIEW,saved_path,ALGEBRA/'PROOF.md',ALGEBRA/'verify.py',PUBLIC/'anchored_graph.py',PUBLIC/'check_scoped_portfolios.py']
    return dict(status='PASS',method=METHOD,keys=[f'{k[0]:x}:{k[1]:x}' for k in KEYS],
        displayed_families=DISPLAY_FAMILIES,local_families=3,proof_families=7,exact_identities=152,
        additional_invasion_guards=[],all_missing_rate_signs='Derived from physicality and hypothetical saturated mean rows; none supplied to the gate.',
        scope='Exactly three recorded local families: both sources23/39, fixed27/57, and terminals44,44+46,or45. No other local application, u/v-positive matrix, or class closure.',
        class_closure=False,source_sha256={str(p):sha(p) for p in paths})
def excludes(key,active,record):
    if not eligible(key,active,record):return False
    verify();return True
if __name__=='__main__':
    output=HERE/'source39-verification.json';output.write_text(json.dumps(dict(status='RUNNING'))+'\n',encoding='utf-8')
    try:
        result=verify();output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8',newline='\n')
        print(json.dumps(dict(status='PASS',local_families=3,identities=152,class_closure=False)))
    except BaseException as exc:
        output.write_text(json.dumps(dict(status='FAIL',error_type=type(exc).__name__,error=str(exc)))+'\n',encoding='utf-8');raise
