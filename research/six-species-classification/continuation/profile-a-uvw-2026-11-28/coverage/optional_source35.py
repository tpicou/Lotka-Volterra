"""Strict uvw-only source35 gate for the two observed residual families.

The broader six-family written theorem is deliberately not exposed. No
additional invasion sign, physical face49, or optional53 when absent is assumed.
"""
from pathlib import Path
from functools import lru_cache
from itertools import combinations
import importlib.util,json,sys
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent))
import optional_certificate_common as c
HERE=Path(__file__).resolve().parent;WORK=HERE.parent
ALGEBRA=WORK/'algebra/source35';REVIEW=WORK/'reviews/source35-independent-review.json'
KEY=(0x5698f2620,0x440030600);KEYS=(KEY,)
METHOD='profile-a-uvw-source35'
FAMILIES=((35,44,46,57),(35,44,46,53,57))
PROOF_FAMILIES={tuple(sorted((35,57,*terminal,*extra))) for n in (1,2)
    for terminal in combinations((44,46),n) for extra in ((),(53,))}
FIELDS=('status','class_closure','exact_identities','identity_labels','positive_polynomials',
    'rejected_controls','displayed_families','faces','scope')
def bindings():
    # The shared routine independently reconstructs all 36 literal entries and
    # the unique canonical permutation on every call.
    binding=dict(c.bindings('source39')[KEY]);move=binding['displayed_to_canonical']
    binding['families']=tuple(sorted(tuple(sorted(move[s] for s in family)) for family in FAMILIES))
    return {KEY:binding}
def eligible(key,active,record):
    if type(key)is not tuple or len(key)!=2 or any(type(x)is not int for x in key) or key!=KEY:return False
    if type(active)not in (tuple,list) or any(type(x)is not int for x in active):return False
    if tuple(active)not in bindings()[KEY]['families']:return False
    if type(record)not in (tuple,list) or len(record)!=3:return False
    scope,hi,lo=record
    if type(scope)is not int or not 0<=scope<1<<64:return False
    if any(type(z)not in (tuple,list) or len(z)!=6 for z in (hi,lo)):return False
    if any(type(x)is not int or not 0<=x<1<<64 for z in (hi,lo) for x in z):return False
    if any(h&l for h,l in zip(hi,lo)):return False
    if any(not scope>>s&1 for s in active):return False
    if any(not hi[i]>>(s^(1<<i))&1 for s in active for i in range(6) if s>>i&1):return False
    return True
def checked_inputs():
    _,shared=c.checked_inputs();paths=dict(shared)
    saved=c.read(ALGEBRA/'verification.json');review=c.read(REVIEW)
    c.need(saved['status']=='PASS' and saved['exact_identities']==62 and saved['class_closure'] is False,'Source35 literal audit incomplete')
    c.need({tuple(x) for x in saved['displayed_families']}==PROOF_FAMILIES,'Source35 written theorem scope differs')
    c.need(review['status']=='PASS' and review.get('findings')==[],'Source35 independent review incomplete')
    for mapping in (saved['source_sha256'],review['source_sha256']):
        for name,h in mapping.items():
            p=c.absolute(name);c.need(c.sha(p)==h,'Changed source35 proof input: '+str(p))
            c.need(str(p) not in paths or paths[str(p)]==h,'Conflicting source35 dependency');paths[str(p)]=h
    reviewed={c.absolute(p):h for p,h in review['source_sha256'].items()}
    for p in (ALGEBRA/'PROOF.md',ALGEBRA/'verify.py',ALGEBRA/'verification.json'):
        c.need(reviewed.get(p.resolve())==c.sha(p),'Independent review does not bind current source35 proof')
    for p in (Path(__file__),REVIEW):paths[str(p.resolve())]=c.sha(p)
    return saved,tuple(sorted(paths.items()))
@lru_cache(maxsize=2)
def fresh_audit(bound_key):
    for p,h in bound_key:c.need(c.sha(p)==h,'Input changed before fresh source35 audit')
    spec=importlib.util.spec_from_file_location('_optional_source35_literal',ALGEBRA/'verify.py')
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    result=module.audit();saved=c.read(ALGEBRA/'verification.json')
    actual_paths=dict(bound_key);c.authenticate_loaded(actual_paths)
    c.need(tuple(sorted(actual_paths.items()))==bound_key,'Actual source35 loaded helper inventory changed')
    for field in FIELDS:c.need(result[field]==saved[field],'Fresh source35 audit differs: '+field)
    for p,h in bound_key:c.need(c.sha(p)==h,'Input changed during source35 audit')
    return tuple((field,json.dumps(result[field],sort_keys=True)) for field in FIELDS)
def verify():
    saved,key=checked_inputs();before=fresh_audit.cache_info();value=fresh_audit(key);after=fresh_audit.cache_info()
    c.need(value==tuple((field,json.dumps(saved[field],sort_keys=True)) for field in FIELDS),'Cached source35 result differs')
    saved_after,key_after=checked_inputs();c.need(saved_after==saved and key_after==key,'Source35 inputs changed during verification')
    return dict(status='PASS',method=METHOD,keys=[f'{KEY[0]:x}:{KEY[1]:x}'],local_families_per_key=2,
        displayed_families=FAMILIES,exact_identities=62,additional_invasion_guards=[],class_closure=False,
        source_sha256=dict(key),cache=dict(hit=after.hits>before.hits,misses=after.misses,hits=after.hits,
            scope='Only the fresh source35 symbolic theorem audit is cached by exact immutable source/runtime hashes. Canonical application guards and all input hashes remain live every call.'))
def excludes(key,active,record):
    if not eligible(key,active,record):return False
    verify();return True
