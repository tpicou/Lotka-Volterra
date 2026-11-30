"""Complete local distinct-face exclusion; no whole-class verdict is asserted."""
from pathlib import Path
from functools import lru_cache
from itertools import permutations, product
import hashlib
import json
import sys

HERE=Path(__file__).resolve().parent
PUBLIC=HERE.parents[2]
sys.path.insert(0,str(PUBLIC))
sys.path.insert(0,str(HERE))
from anchored_graph import canonical_masks
from unresolved import recipient_pattern
from actual_algebra import verify_algebra
from coefficient_certificates import verify_coefficients

BASE='-+000-/0-00+0/00-0++/00--0-/0--+-0/+00+0-'
SHARED_HIGH=((26,0),(26,5),(28,0),(28,1),(37,3),(44,4))


@lru_cache(maxsize=1)
def bindings():
    result={}
    for m,n,t,p in product((0,1),repeat=4):
        rows=[list(row) for row in BASE.split('/')]
        for on,i,j in ((m,2,1),(n,0,4),(t,0,3),(p,5,1)):
            if on:rows[i][j]='+'
        key=canonical_masks(rows)
        target=recipient_pattern(*key).split('/')
        perm=next(order for order in permutations(range(6))
                  if all(rows[i][j]==target[order[i]][order[j]]
                         for i in range(6) for j in range(6)))
        def moved(s):return sum(1<<perm[i] for i in range(6) if s>>i&1)
        if key in result:raise ValueError('Repeated canonical profile')
        result[key]=dict(
          optional=dict(m=m,n=n,t=t,p=p),
          display='/'.join(''.join(row) for row in rows),permutation=perm,
          active51=tuple(sorted(map(moved,(26,28,37,44,51)))),
          active50=tuple(sorted(map(moved,(26,28,37,44,50)))),
          active5051=tuple(sorted(map(moved,(26,28,37,44,50,51)))),
          high51=tuple((moved(s),perm[i]) for s,i in SHARED_HIGH+((51,2),)),
          high50=tuple((moved(s),perm[i]) for s,i in SHARED_HIGH+((50,2),)))
    return result


@lru_cache(maxsize=1)
def verify():
    algebra=verify_algebra()
    coefficients=verify_coefficients()
    if algebra['identity_count']!=64:raise ValueError('Identity inventory changed')
    if len(bindings())!=16:raise ValueError('Optional-profile inventory changed')
    paths=[HERE/'PROOF.md',HERE/'actual_algebra.py',HERE/'coefficient_certificates.py',
           HERE/'local_certificate.py',PUBLIC/'exact_polynomials.py',
           PUBLIC/'distinct_certificate.py',PUBLIC/'anchored_graph.py',PUBLIC/'unresolved.py']
    return dict(status='PASS',scope=__doc__,identity_count=algebra['identity_count'],
      identities=algebra['identities'],positive_coefficient_count=coefficients['positive_coefficient_count'],
      certificates=coefficients['certificates'],
      parameters='a,b,c,d,e,f,g,h,i,j,k,ell>0; m,n,t,p>=0',
      profiles={f'{a:x}:{b:x}':entry for (a,b),entry in bindings().items()},
      dependency_sha256={str(path):hashlib.sha256(path.read_bytes()).hexdigest() for path in paths})


def excludes(key,active,record):
    if type(key) is not tuple or len(key)!=2 or any(type(x) is not int for x in key):return False
    binding=bindings().get(key)
    if binding is None:return False
    if not isinstance(active,(tuple,list)) or any(type(x) is not int for x in active):return False
    active=tuple(active)
    if active==binding['active51']:high=binding['high51']
    elif active in (binding['active50'],binding['active5051']):high=binding['high50']
    else:return False
    if not isinstance(record,(tuple,list)) or len(record)!=3:return False
    scope,hi,lo=record
    if type(scope) is not int or not 0<=scope<2**64:return False
    if any(not isinstance(v,(tuple,list)) or len(v)!=6 for v in (hi,lo)):return False
    if any(type(x) is not int or not 0<=x<2**64 for v in (hi,lo) for x in v):return False
    if any(h&l for h,l in zip(hi,lo)):return False
    if any(not(scope>>s&1) for s in active):return False
    if any(not(hi[i]>>(s^(1<<i))&1) for s in active for i in range(6) if s>>i&1):return False
    if any(not(hi[i]>>s&1) for s,i in high):return False
    verify()
    return True


if __name__=='__main__':
    report=verify()
    (HERE/'local-verification.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({key:report[key] for key in ('status','identity_count','positive_coefficient_count')}))
