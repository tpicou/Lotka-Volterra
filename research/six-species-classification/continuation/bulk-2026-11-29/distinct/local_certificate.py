"""Local distinct-five exclusion allowing B21=m, B04=n, B03=t >= 0.

Exact algebra and guarded application only; no root coverage or class verdict.
"""
from pathlib import Path
from functools import lru_cache
from itertools import permutations, product
import hashlib
import json
import sys

HERE = Path(__file__).resolve().parent
PUBLIC = HERE.parents[2]
sys.path.insert(0, str(PUBLIC))
from exact_polynomials import Ring
from anchored_graph import canonical_masks
from unresolved import recipient_pattern
import distinct_certificate as inherited

DISPLAY_ACTIVE = (26, 28, 37, 44, 51)
DISPLAY_HIGH = ((26, 0), (26, 5), (28, 0), (28, 1), (37, 3), (44, 4), (51, 2))
BASE = '-+000-/0-00+0/00-0++/00--0-/0--+-0/+00+0-'


@lru_cache(maxsize=1)
def bindings():
    result = {}
    for m, n, t in product((0, 1), repeat=3):
        rows = [list(r) for r in BASE.split('/')]
        for on, i, j in ((m, 2, 1), (n, 0, 4), (t, 0, 3)):
            if on:
                rows[i][j] = '+'
        display = '/'.join(''.join(r) for r in rows)
        key = canonical_masks(rows)
        target = recipient_pattern(*key).split('/')
        perm = next(p for p in permutations(range(6))
                    if all(rows[i][j] == target[p[i]][p[j]] for i in range(6) for j in range(6)))
        moved = lambda s: sum(1 << perm[i] for i in range(6) if s >> i & 1)
        if key in result:
            raise ValueError('Two optional profiles have the same canonical key')
        result[key] = dict(optional=dict(m=m, n=n, t=t), display=display,
                           permutation=perm, active=tuple(sorted(map(moved, DISPLAY_ACTIVE))),
                           high=tuple((moved(s), perm[i]) for s, i in DISPLAY_HIGH))
    return result


@lru_cache(maxsize=1)
def verify():
    ring = Ring(('a','b','c','d','e','f','g','h','i','j','k','ell','m','n','t'))
    a,b,c,d,e,f,g,h,i,j,k,ell,m,n,t = [ring.variable(name) for name in ring.names]
    a0 = a+n+t
    d0 = d+m
    P=1+b*k; Q=1+c*h; K=i+f*j; R=1+d*K; R0=1+d0*K
    VD=1+ell*(e*f+g); T=a0*k+ell; S=i+j*(f+g); q=i-j; H=1+h+S; S0=d0*P+e*T
    VB=h+e*K+g*j
    matrix=[[-1,a,0,t,n,-b],[0,-1,0,0,c,0],[0,m,-1,0,d,e],
            [0,0,-f,-1,0,-g],[0,-h,-i,j,-1,0],[k,0,0,ell,0,-1]]
    matrix=[[ring(v) if type(v) is int else v for v in row] for row in matrix]
    intrinsic=[-sum(row,ring(0)) for row in matrix]
    den={26:Q,28:R,37:P,44:VD,51:P*Q}
    residents={
        26:{1:Q+c*S,3:Q*(1+f+g),4:Q+S},
        28:{2:1-e-m+d*S+d*h,
            3:1+g+e*f+d*i+d*g*i+d*f*j-d*f*h+f*m,
            4:R+VB+m*K},
        37:{0:P-a0+b*ell,2:P-S0,5:P-T},
        44:{2:1-d0-d0*ell*g+e*ell*f-e*k+ell*g,
            3:VD+d0*f+k*(e*f+g),5:VD+d0*ell*f-k},
        51:{0:P*Q-t*Q+b*ell*Q+(a*c+n)*q,
            1:P*(Q+c*q),4:P*(Q+q),
            5:P*Q-(ell+k*t)*Q+k*(a*c+n)*q}}
    A0=(1+b)*Q+(a*c+n)*S+t*(f+g)*Q
    A2=(e-1)*Q-(d+c*m)*S
    A5=1-k+ell*(f+g)
    B0=(1-a+b)*R+t*(residents[28][3]-R)+n*(residents[28][4]-R)
    B1=R+c*(VB+m*K)
    B5=k-1-ell*(g+e*f)+d*(k-1-ell*g)*i+d*f*(k-1)*j+ell*d*f*h-ell*f*m
    C3=P+f*S0+g*T
    C4=P*(j-h-1)-i*S0
    D0old=(a0-1)*VD+b*d0*ell*f-b*k
    D0=D0old-t*residents[44][3]
    Li=d0*(1+ell*g)+e*k; Lj=f*(d0+e*k)+g*k
    D4=VD*(1+h)+Li*i+Lj*j
    E2=Q*(P-e*(ell+k*t))+(d+c*m)*P*q+e*k*(a*c+n)*q
    E3=g*k*(a*c+n)*q-Q*(P*(1+f)+g*(ell+k*t))
    growth={26:{0:A0,2:-A2,5:Q*A5},28:{0:B0,1:B1,5:-B5},
            37:{1:-(c-1)*P,3:C3,4:-C4},44:{0:-D0,1:-(c-1)*VD,4:D4},
            51:{2:E2,3:-E3}}
    checks=[]
    def equal(name,left,right=0):
        if (left-right).terms:
            raise ValueError('Identity failed: '+name)
        checks.append(name)
    for support,point in residents.items():
        live=tuple(point); determinant=ring(0)
        for perm in permutations(range(len(live))):
            inversions=sum(perm[r]>perm[s] for r in range(len(live)) for s in range(r+1,len(live)))
            term=ring((-1)**inversions)
            for row,col in enumerate(perm):
                term=term*(-matrix[live[row]][live[col]])
            determinant=determinant+term
        equal(f'determinant {support}',determinant,den[support])
        if not den[support].terms or any(v<=0 for v in den[support].terms.values()):
            raise ValueError('Denominator has no positive coefficient certificate')
        for row in range(6):
            actual=intrinsic[row]*den[support]+sum((matrix[row][col]*v for col,v in point.items()),ring(0))
            equal(f'actual growth {support}:{row}',actual,ring(0) if row in point else growth[support][row])
    v0=1-k+ell*(g+e*f); zeta=k-1-ell*g; w=(1+f)*(k-1)-ell*g
    Z=zeta*q+w*j+ell*f*h; B50=-v0+d0*Z
    equal('actual B5 cone decomposition',B5,-v0+d*Z-ell*f*m)
    equal('undivided formal B5 transfer',B50-B5,m*(Z+ell*f))
    equal('rational B5 transfer',R*B50-R0*B5,ell*f*m*(1+h+g*j+(d0+e)*K))
    equal('positive v0',v0,A5+ell*f*(e-1))
    equal('negative zeta from w',(1+f)*zeta,w-ell*g*f)
    equal('A0 source lower bound',A0-(1+b)*Q,(a*c+n)*S+t*(f+g)*Q)
    equal('A2 loss upper bound',(e-1)*Q-A2,(d+c*m)*S)
    equal('actual source ratio',g*E2-e*E3,g*P*Q+g*(d+c*m)*P*q+e*(1+f)*P*Q)
    equal('E3 forces q positive',E3,g*k*(a*c+n)*q-Q*(P*(1+f)+g*(ell+k*t)))
    equal('C positive population budget',residents[37][2],(1-d0)*P-e*T)
    equal('D actual-to-formal loss',D0old-D0,t*residents[44][3])
    U=e*(1+b)*C3*VD+g*(e-1)*D0old*P
    V=e*(1+b)*C3*Li+g*(e-1)*D0old*S0
    W=e*(1+b)*C3*Lj-g*(e-1)*D0old*P
    gap_old=e*(1+b)*C3*D4-g*(e-1)*C4*D0old
    gap_actual=e*(1+b)*C3*D4-g*(e-1)*C4*D0
    equal('formal strong gap decomposition',gap_old,U*(1+h)+V*q+(V+W)*j)
    equal('actual strong gap improvement',gap_actual-gap_old,g*(e-1)*C4*t*residents[44][3])
    # Every specialisation remains a literal exact identity, not an inferred sign transfer.
    for optional in product((0,1),repeat=3):
        for support in den:
            specialized=den[support]
            for name,on in zip(('m','n','t'),optional):
                if not on:
                    specialized=specialized.substitute(name,ring(0))
            if not specialized.terms or any(coef<=0 for coef in specialized.terms.values()):
                raise ValueError('Vanishing optional coefficient lost denominator positivity')
    old=inherited.verify()
    if old['positive_coefficient_count']!=10753:
        raise ValueError('Inherited positive certificate inventory changed')
    dependencies=[PUBLIC/'distinct_certificate.py', PUBLIC/'exact_polynomials.py',
                  PUBLIC/'continuation/twelve-next-2026-11-27/distinct/PROOF.md',
                  PUBLIC/'continuation/distinct-m-2026-11-28/PROOF.md']
    return dict(status='PASS',scope=__doc__,identity_count=len(checks),identities=checks,
                optional_parameters='m=B21>=0, n=B04>=0, t=B03>=0; B51 remains zero',
                profiles={f'{s:x}:{neg:x}':record for (s,neg),record in bindings().items()},
                inherited_positive_coefficient_count=old['positive_coefficient_count'],
                inherited_certificates=old['certificates'],
                dependency_sha256={str(path):hashlib.sha256(path.read_bytes()).hexdigest() for path in dependencies})


def excludes(key,active,record):
    if type(key) is not tuple or len(key)!=2 or any(type(x) is not int for x in key):
        return False
    binding=bindings().get(key)
    if binding is None:
        return False
    if not isinstance(active,(tuple,list)) or any(type(x) is not int for x in active) or tuple(active)!=binding['active']:
        return False
    if not isinstance(record,(tuple,list)) or len(record)!=3:
        return False
    scope,hi,lo=record
    if type(scope) is not int or not 0<=scope<2**64:
        return False
    if any(not isinstance(v,(tuple,list)) or len(v)!=6 for v in (hi,lo)):
        return False
    if any(type(x) is not int or not 0<=x<2**64 for v in (hi,lo) for x in v):
        return False
    if any(h&l for h,l in zip(hi,lo)):
        return False
    if any(not(scope>>s&1) for s in active):
        return False
    if any(not(hi[i]>>(s^(1<<i))&1) for s in active for i in range(6) if s>>i&1):
        return False
    if any(not(hi[i]>>s&1) for s,i in binding['high']):
        return False
    verify()
    return True


if __name__=='__main__':
    report=verify()
    report['source_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    proof=HERE/'PROOF.md'
    if proof.exists():
        report['proof_sha256']=hashlib.sha256(proof.read_bytes()).hexdigest()
    (HERE/'local-verification.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:report[k] for k in ('status','identity_count','inherited_positive_coefficient_count')}))
