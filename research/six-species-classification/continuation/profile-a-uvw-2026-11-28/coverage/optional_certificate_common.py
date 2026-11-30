"""Strict local optional-family guards with immutable-input theorem caching.

The three literal optional keys are admitted only for the local families below.
The initial six all-three-optionals residuals remain outside these two gates.
"""
from pathlib import Path
from functools import lru_cache
from itertools import combinations,permutations
import hashlib,importlib.util,json,sys
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent;WORK=HERE.parent;PUBLIC=HERE.parents[2];REPO=HERE.parents[4]
ALGEBRA=WORK.parent/'profile-a-w-2026-11-28/algebra/general-optional'
REVIEW=WORK/'reviews/generic-optional-independent-review.json'
RUNTIME=HERE/'runtime-lock.json'
KEYS=((0x3639b0520,0x140900500),(0x663d12160,0x440c12000),(0x5698f2620,0x440030600))
OPTIONALS={KEYS[0]:5,KEYS[1]:6,KEYS[2]:7}
PERMUTATIONS={KEYS[0]:(5,0,4,1,3,2),KEYS[1]:(5,0,1,2,3,4),KEYS[2]:(5,0,3,1,2,4)}
POOL=tuple(sorted(tuple(sorted((*ss,27,57,*tt))) for n in range(1,4) for ss in combinations((7,15,23),n)
    for m in range(1,4) for tt in combinations((44,45,46),m)))
PAIR=((23,27,39,44,57),(23,27,39,44,46,57),(23,27,39,45,57))
PROOF_PAIR=tuple(tuple(sorted((23,27,39,57,*tt))) for m in range(1,4) for tt in combinations((44,45,46),m))
FIELDS=('status','scope','displayed_families','exact_identities','identity_labels','positive_polynomial_certificates','rejected_controls','final_gap','faces','class_closure')
sys.path.insert(0,str(PUBLIC))
from anchored_graph import canonical_masks
from check_scoped_portfolios import pattern_from_masks
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text(encoding='utf-8'))
def need(ok,why):
    if not ok:raise ValueError(why)
def absolute(p):
    path = Path(p)
    if path.parts[:1] == ('site-packages',):
        _, package, *parts = path.parts
        if package not in ('sympy', 'mpmath'):
            raise ValueError('Unexpected symbolic package: ' + package)
        return Path(importlib.util.find_spec(package).origin).resolve().parent.joinpath(*parts)
    return (REPO / path).resolve()
def package_roots():
    from importlib.util import find_spec
    return {name: Path(find_spec(name).origin).resolve().parent for name in ('sympy', 'mpmath')}

def runtime_files(runtime):
    roots = package_roots()
    result = {}
    for label, digest in runtime['files_sha256'].items():
        prefix, package, relative = label.split('/', 2)
        need(prefix == 'site-packages' and package in roots, 'Unexpected package in runtime manifest')
        result[str((roots[package] / relative).resolve())] = digest
    return result

def families(kind):
    need(kind in ('source-pool','source39'),'Unknown local theorem family')
    return POOL if kind=='source-pool' else PAIR
def authenticate_loaded(paths):
    """Bind actual imported package locations, including a staged public copy."""
    for name,module in list(sys.modules.items()):
        if name=='sympy' or name.startswith('sympy.') or name=='mpmath' or name.startswith('mpmath.'):
            filename=getattr(module,'__file__',None)
            need(filename is not None,'Loaded symbolic module has no authenticated file: '+name)
            p=Path(filename).resolve();need(str(p) in paths and sha(p)==paths[str(p)],'Unpinned loaded symbolic module: '+name)
    for name,func in (('anchored_graph',canonical_masks),('check_scoped_portfolios',pattern_from_masks)):
        module=sys.modules[name];p=Path(module.__file__).resolve();expected=(PUBLIC/(name+'.py')).resolve()
        need(str(expected) in paths and sha(p)==paths[str(expected)],'Actual canonical helper differs: '+name)
        need(Path(func.__code__.co_filename).resolve()==p,'Canonical function came from another source: '+name)
        need(str(p) not in paths or paths[str(p)]==paths[str(expected)],'Conflicting actual helper digest')
        paths[str(p)]=paths[str(expected)]
def bindings(kind):
    answer={}
    for key in KEYS:
        optional=OPTIONALS[key];literal=[list(r) for r in ('-+00-+','--+000','00--0+','00+-+0','+000-0','-00-0-')]
        for bit,i,j,sign in ((1,0,2,'+'),(2,1,5,'+'),(4,5,4,'-')):
            if optional&bit:literal[i][j]=sign
        literal=[''.join(r) for r in literal];target=pattern_from_masks(*key).split('/')
        need(canonical_masks(literal)==key,'Literal canonical key differs')
        matches=[p for p in permutations(range(6)) if all(literal[i][j]==target[p[i]][p[j]] for i in range(6) for j in range(6))]
        need(matches==[PERMUTATIONS[key]],'Full matrix permutation differs or is nonunique')
        perm=matches[0]
        def move(face):return sum(1<<perm[i] for i in range(6) if face>>i&1)
        answer[key]=dict(optional_bits=optional,u=bool(optional&1),v=bool(optional&2),w=True,
            profile='/'.join(literal),pattern='/'.join(target),profile_to_canonical=perm,
            displayed_to_canonical={s:move(s) for s in range(64)},
            families=tuple(sorted(tuple(sorted(move(s) for s in family)) for family in families(kind))))
    return answer
def eligible(kind,key,active,record):
    if type(key)is not tuple or len(key)!=2 or any(type(x)is not int for x in key) or key not in KEYS:return False
    if type(active)not in (tuple,list) or any(type(x)is not int for x in active):return False
    if tuple(active)not in bindings(kind)[key]['families']:return False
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
    saved=read(ALGEBRA/'verification.json');review=read(REVIEW);runtime=read(RUNTIME)
    need(saved['status']=='PASS' and saved['exact_identities']==225 and saved['class_closure'] is False,'Literal audit incomplete')
    need({tuple(x) for x in saved['displayed_families']}==set(POOL)|set(PROOF_PAIR),'Written proof scope differs')
    need(review['status']=='PASS' and review.get('findings')==[],'Independent proof review incomplete')
    need(runtime['status']=='PINNED' and runtime['purpose']=='Local symbolic theorem cache inputs; not a scientific/public baseline.','Wrong runtime lock')
    paths={}
    locked = runtime_files(runtime)
    for mapping in (saved['source_sha256'],review['source_sha256'],locked):
        for name,h in mapping.items():
            p=absolute(name);need(sha(p)==h,'Changed local proof/runtime input: '+str(p))
            need(str(p) not in paths or paths[str(p)]==h,'Conflicting dependency digest');paths[str(p)]=h
    reviewed={absolute(p):h for p,h in review['source_sha256'].items()}
    for p in (ALGEBRA/'PROOF.md',ALGEBRA/'verify.py',ALGEBRA/'verification.json'):
        need(reviewed.get(p.resolve())==sha(p),'Independent review does not bind current proof/audit')
    installed = {str(p.resolve()) for root in package_roots().values()
                 for p in root.rglob('*') if p.is_file() and '__pycache__' not in p.parts
                 and p.suffix in ('.py', '.pyd', '.dll', '.exe')}
    need(installed == set(locked), 'Runtime file inventory changed')
    interpreter = Path(sys.executable).resolve()
    paths[str(interpreter)] = sha(interpreter)
    # Pin exactly the unchanged current scientific sources used by the literal
    # binding and FastRules audit, using the already authenticated case reports.
    for key in KEYS:
        audit_path=HERE/(f'{key[0]:x}-{key[1]:x}.json');audit=read(audit_path)
        need(audit['status']=='PASS' and audit['key']==f'{key[0]:x}:{key[1]:x}','Selected literal root audit incomplete')
        paths[str(audit_path)]=sha(audit_path)
        for name,h in audit['source_sha256'].items():
            p=absolute(name);need(sha(p)==h,'Frozen root/binding source changed: '+str(p));paths[str(p)]=h
    for p in (Path(__file__),HERE/'optional_sources.py',HERE/'optional_source39.py',REVIEW,RUNTIME):paths[str(p.resolve())]=sha(p)
    authenticate_loaded(paths)
    return saved,tuple(sorted(paths.items()))
@lru_cache(maxsize=4)
def fresh_audit(kind,bound_key):
    """Cache theorem truth only; every application still checks its own guards."""
    need(kind in ('source-pool','source39'),'Invalid theorem cache partition')
    for p,h in bound_key:need(sha(p)==h,'Input changed before fresh audit')
    spec=importlib.util.spec_from_file_location('_optional_literal_'+kind.replace('-','_'),ALGEBRA/'verify.py')
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    result=module.audit();saved=read(ALGEBRA/'verification.json')
    actual_paths=dict(bound_key);authenticate_loaded(actual_paths)
    need(tuple(sorted(actual_paths.items()))==bound_key,'Actual loaded audit helper inventory changed')
    for field in FIELDS:need(result[field]==saved[field],'Fresh exact audit differs: '+field)
    for p,h in bound_key:need(sha(p)==h,'Input changed during fresh audit')
    return tuple((field,json.dumps(result[field],sort_keys=True)) for field in FIELDS)
def verify(kind):
    saved,key=checked_inputs();before=fresh_audit.cache_info()
    value=fresh_audit(kind,key);after=fresh_audit.cache_info()
    need(value==tuple((field,json.dumps(saved[field],sort_keys=True)) for field in FIELDS),'Cached theorem result differs')
    saved_after,key_after=checked_inputs();need(key_after==key and saved_after==saved,'Inputs changed during verification')
    return dict(status='PASS',method='profile-a-uvw-'+kind,keys=[f'{a:x}:{b:x}' for a,b in KEYS],
        local_families_per_key=len(families(kind)),displayed_families=families(kind),exact_identities=225,
        additional_invasion_guards=[],class_closure=False,source_sha256=dict(key),
        cache=dict(hit=after.hits>before.hits,misses=after.misses,hits=after.hits,
            scope='Only the fresh symbolic theorem audit is cached per theorem kind and exact immutable source/runtime hash tuple. Every call rehashes all inputs and independently checks actual application eligibility.'))
def excludes(kind,key,active,record):
    if not eligible(kind,key,active,record):return False
    verify(kind);return True
