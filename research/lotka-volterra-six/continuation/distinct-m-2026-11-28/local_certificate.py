"""Exact local five-face extension for 1cd50aa20:c800a000; no class verdict."""
from pathlib import Path
from functools import lru_cache
from itertools import permutations
import hashlib
import json
import sys

HERE=Path(__file__).resolve().parent
PUBLIC=HERE.parents[1]
sys.path.insert(0,str(PUBLIC))
from exact_polynomials import Ring
import distinct_certificate as inherited

KEY=(int('1cd50aa20',16),int('c800a000',16))
PERM=(0,4,2,1,3,5)
DISPLAY='-+000-/0-00+0/0+-0++/00--0-/0--+-0/+00+0-'
DISPLAY_ACTIVE=(26,28,37,44,51)
DISPLAY_HIGH=((26,0),(26,5),(28,0),(28,1),(37,3),(44,4),(51,2))
def moved(s):return sum(1<<PERM[i] for i in range(6) if s>>i&1)
ACTIVE=tuple(sorted(map(moved,DISPLAY_ACTIVE)))
HIGH=tuple((moved(s),PERM[i]) for s,i in DISPLAY_HIGH)
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()

@lru_cache(maxsize=1)
def verify():
    ring=Ring(('a','b','c','d','e','f','g','h','i','j','k','ell','m'))
    a,b,c,d,e,f,g,h,i,j,k,ell,m=[ring.variable(n) for n in ring.names]
    d0=d+m;P=1+b*k;Q=1+c*h;K=i+f*j;R=1+d*K;R0=1+d0*K
    VD=1+ell*(e*f+g);T=a*k+ell;S=i+j*(f+g);q=i-j;H=1+h+S;S0=d0*P+e*T
    VB=h+e*K+g*j
    matrix=[[-1,a,0,0,0,-b],[0,-1,0,0,c,0],[0,m,-1,0,d,e],
      [0,0,-f,-1,0,-g],[0,-h,-i,j,-1,0],[k,0,0,ell,0,-1]]
    matrix=[[ring(x) if type(x) is int else x for x in row] for row in matrix]
    r=[-sum(row,ring(0)) for row in matrix]
    den={26:Q,28:R,37:P,44:VD,51:P*Q}
    residents={
      26:{1:Q+c*S,3:Q*(1+f+g),4:Q+S},
      28:{2:1-e-m+d*S+d*h,3:1+g+e*f+d*i+d*g*i+d*f*j-d*f*h+f*m,4:R+VB+m*K},
      37:{0:P-a+b*ell,2:P-S0,5:P-T},
      44:{2:1-d0-d0*ell*g+e*ell*f-e*k+ell*g,3:VD+d0*f+k*(e*f+g),5:VD+d0*ell*f-k},
      51:{0:P*Q+a*c*q+b*ell*Q,1:P*(Q+c*q),4:P*(Q+q),5:P*Q+a*c*k*q-ell*Q}}
    A0=(1+b)*Q+a*c*S;A2=(e-1)*Q-(d+c*m)*S;A5=1-k+ell*(f+g)
    B0=1-a+b;B1=R+c*(VB+m*K)
    B5=k-1-ell*(g+e*f)+d*(k-1-ell*g)*i+d*f*(k-1)*j+ell*d*f*h-ell*f*m
    C3=P+f*S0+g*T;C4=P*(j-h-1)-i*S0
    D0=(a-1)*VD+b*d0*ell*f-b*k;Li=d0*(1+ell*g)+e*k;Lj=f*(d0+e*k)+g*k
    D4=VD*(1+h)+Li*i+Lj*j
    E2=Q*(P-e*ell)+(d+c*m)*P*q+e*a*c*k*q
    E3=a*c*g*k*q-Q*(P*(1+f)+g*ell)
    growth={26:{0:A0,2:-A2,5:Q*A5},28:{0:R*B0,1:B1,5:-B5},
      37:{1:-(c-1)*P,3:C3,4:-C4},44:{0:-D0,1:-(c-1)*VD,4:D4},51:{2:E2,3:-E3}}
    checks=[]
    def equal(name,left,right=0):
        if (left-right).terms:raise ValueError('Identity failed: '+name)
        checks.append(name)
    for support,point in residents.items():
        live=tuple(point);det=ring(0)
        for perm in permutations(range(len(live))):
            inversions=sum(perm[t]>perm[u] for t in range(len(live)) for u in range(t+1,len(live)))
            term=ring((-1)**inversions)
            for row,col in enumerate(perm):term=term*(-matrix[live[row]][live[col]])
            det=det+term
        equal(f'determinant {support}',det,den[support])
        if not den[support].terms or any(v<=0 for v in den[support].terms.values()):
            raise ValueError('Denominator lacks strictly positive coefficient certificate')
        for row in range(6):
            actual=r[row]*den[support]+sum((matrix[row][col]*value for col,value in point.items()),ring(0))
            equal(f'actual growth {support}:{row}',actual,ring(0) if row in point else growth[support][row])
    v0=1-k+ell*(g+e*f);zeta=k-1-ell*g;w=(1+f)*(k-1)-ell*g
    Z=zeta*q+w*j+ell*f*h;B50=-v0+d0*Z
    equal('actual B5 cone decomposition',B5,-v0+d*Z-ell*f*m)
    equal('undivided B5 formal transfer',B50-B5,m*(Z+ell*f))
    equal('strict actual/formal B5 difference',R*B50-R0*B5,ell*f*m*(1+h+g*j+(d0+e)*K))
    equal('B resident coordinate formula',residents[28][2],1-d0-e+d*H)
    equal('B third coordinate formula',residents[28][3],(1+f+g)*R-f*residents[28][2])
    equal('B fourth coordinate formula',residents[28][4],H*R-K*residents[28][2])
    equal('A loss transfer',A2,((e-1)*Q-d0*S)-m*(c-1)*S)
    equal('E gain transfer',E2,(Q*(P-e*ell)+d0*P*q+e*a*c*k*q)+m*(c-1)*P*q)
    equal('actual source ratio',g*E2-e*E3,g*P*Q+g*(d+c*m)*P*q+e*(1+f)*P*Q)
    equal('actual A0 lower bound',A0-(1+b)*Q,a*c*S)
    equal('actual A2 upper bound',(e-1)*Q-A2,(d+c*m)*S)
    equal('positive v0',v0,A5+ell*f*(e-1))
    equal('E3 forces positive q',E3,a*c*g*k*q-Q*(P*(1+f)+g*ell))
    equal('C physical d0 budget',residents[37][2],(1-d0)*P-e*T)
    equal('negative zeta from w',(1+f)*zeta,w-ell*g*f)
    U=e*(1+b)*C3*VD+g*(e-1)*D0*P
    V=e*(1+b)*C3*Li+g*(e-1)*D0*S0
    W=e*(1+b)*C3*Lj-g*(e-1)*D0*P
    gap=e*(1+b)*C3*D4-g*(e-1)*C4*D0
    equal('strong gap with d0',gap,U*(1+h)+V*q+(V+W)*j)
    equal('C4 physical h budget',C4,P*(j-h-1)-i*S0)
    # Reconstruct the growth-row change coefficient by coefficient.
    old=[row[:] for row in matrix];old[2][1]=ring(0);old[2][4]=d0
    rold=[-sum(row,ring(0)) for row in old]
    for row in range(6):
        equal(f'row-change constant {row}',r[row]-rold[row])
        for col in range(6):
            wanted=m if (row,col)==(2,1) else -m if (row,col)==(2,4) else ring(0)
            equal(f'row-change coefficient {row}:{col}',matrix[row][col]-old[row][col],wanted)
    from anchored_graph import canonical_masks
    if canonical_masks(DISPLAY.split('/'))!=KEY:raise ValueError('Wrong canonical class')
    canonical=[['0']*6 for _ in range(6)]
    for row in range(6):
        for col in range(6):canonical[PERM[row]][PERM[col]]=DISPLAY.split('/')[row][col]
    pattern='/'.join(''.join(row) for row in canonical)
    from check_scoped_portfolios import pattern_from_masks
    if pattern_from_masks(*KEY)!=pattern:raise ValueError('Wrong explicit canonical permutation')
    old_certificate=inherited.verify()
    if old_certificate['positive_coefficient_count']!=10753:raise ValueError('Inherited coefficient inventory changed')
    dependencies=[PUBLIC/'distinct_certificate.py',PUBLIC/'exact_polynomials.py',
      PUBLIC/'continuation/twelve-next-2026-11-27/distinct/PROOF.md']
    return dict(status='PASS',scope=__doc__,key=f'{KEY[0]:x}:{KEY[1]:x}',pattern=pattern,
      parameters='a,b,c,d,e,f,g,h,i,j,k,ell>0; m>=0 locally, m>0 for the new canonical class',
      profile_to_canonical=PERM,displayed_active=DISPLAY_ACTIVE,active=ACTIVE,high_guards=HIGH,
      identity_count=len(checks),identities=checks,positive_denominators=list(den),
      inherited_positive_coefficient_count=old_certificate['positive_coefficient_count'],
      inherited_certificates=old_certificate['certificates'],
      dependency_sha256={str(p):sha(p) for p in dependencies},
      excludes_scope='Exactly five physical occupied supports and all seven high-growth guards; no class coverage')

def excludes(key,active,record):
    if type(key) is not tuple or len(key)!=2 or any(type(x) is not int for x in key) or key!=KEY:return False
    if not isinstance(active,(tuple,list)) or any(type(x) is not int for x in active) or tuple(active)!=ACTIVE:return False
    if not isinstance(record,(tuple,list)) or len(record)!=3:return False
    scope,hi,lo=record
    if type(scope) is not int or not 0<=scope<2**64:return False
    if any(not isinstance(v,(tuple,list)) or len(v)!=6 for v in (hi,lo)):return False
    if any(type(x) is not int or not 0<=x<2**64 for v in (hi,lo) for x in v):return False
    if any(h&l for h,l in zip(hi,lo)):return False
    if any(not(scope>>s&1) for s in active):return False
    if any(not(hi[t]>>(s^(1<<t))&1) for s in active for t in range(6) if s>>t&1):return False
    if any(not(hi[t]>>s&1) for s,t in HIGH):return False
    verify();return True

if __name__=='__main__':
    out=HERE/'local-verification.json'
    out.write_text(json.dumps({'status':'RUNNING','scope':__doc__})+'\n',encoding='utf-8')
    try:
        report=verify();report['source_sha256']=sha(Path(__file__));report['proof_sha256']=sha(HERE/'PROOF.md')
        out.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
        print(json.dumps({k:report[k] for k in ['status','key','identity_count','inherited_positive_coefficient_count']}))
    except BaseException as exc:
        out.write_text(json.dumps({'status':'FAIL','error':str(exc)},indent=2)+'\n',encoding='utf-8')
        raise
