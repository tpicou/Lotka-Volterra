"""Exact algebra and strict applicability for the 6a1918 five-support exclusion.
See PROOF.md. This module does not enumerate roots or claim a full-class verdict.
"""
from pathlib import Path
from itertools import permutations
from functools import lru_cache
import hashlib,json,sys
PUBLIC=Path(__file__).resolve().parent
sys.path.insert(0,str(PUBLIC))
from exact_polynomials import Ring
KEY=(0x6a1918a10,0x601008a00)
PATTERN="-000-0/0-000+/00-+00/0---0-/+0+0--/0-0++-"
OLD_TO_CANONICAL=(1,0,2,3,4,5)
ACTIVE=(12,28,42,49,50)
OLD_ACTIVE=(12,28,41,49,50)
HIGH=((0,50),(2,41),(3,49),(5,28))
LOW=((1,49),)

@lru_cache(maxsize=1)
def verify():
    names=('a','b','c','d','f','g','h','i','j','k','ell','m','T','p','w')
    ring=Ring(names)
    a,b,c,d,f,g,h,i,j,k,ell,m,T,p,w=[ring.variable(x) for x in names]
    P=1+a*i;Q=1+b*g;T0=1+c*d;v=f+a*m
    D=P+j*v;DA=P+k*h;DB=Q+k*h;S=g+ell;I=i-j
    W=j+k*S;M=h*j-S*P;Z=I*Q-k*ell;R1=DA-a*W
    R=T0*(1-g+h)+ell*c*(f+m)
    U=T0*(1+i-k)+j*(f+m);V=U+k*R
    F=D*(1-S)+h*(k-j*d);G=T0*P+v*(j+c*k)
    H=(1+d)*DA+v*W;J=DB+a*Z;K=(1+d+m)*DB-f*Z
    B=[[-1,0,0,0,0,a],[0,-1,0,0,-b,0],[0,0,-1,c,0,0],
       [-m,0,-d,-1,0,-f],[0,g,ell,0,-1,-h],[-i,0,0,j,k,-1]]
    r=[-sum(row,ring(0)) for row in B]
    residents={
        12:{2:T0+c*(f+m),3:T0+f+m},
        28:{2:T0+c*(f+m),3:T0+f+m,4:R},
        41:{0:D+a*(j*d-k),3:D+d*P+v*k,5:D+j*d-k},
        49:{0:DA-a*W,4:DA+M,5:DA-W},
        50:{1:DB+b*(ell+h*I),4:DB-ell-h*I,5:DB+Z}}
    growth={12:{0:(1-a)*T0,1:(1+b)*T0,4:R,5:U},
        28:{0:(1-a)*T0,1:(1+b)*T0-b*R,5:V},
        41:{1:(1+b)*D,2:G,4:F},
        49:{1:DA-b*M,2:(1-c)*DA,3:H},
        50:{0:J,2:(1-c)*DB,3:K}}
    denominators={12:T0,28:T0,41:D,49:DA,50:DB}
    checked=[]
    def equal(name,left,right=0):
        if (left-right).terms:raise ValueError("Failed exact identity: "+name)
        checked.append(name)
    for support,point in residents.items():
        den=denominators[support]
        if not den.terms or any(v<=0 for v in den.terms.values()):raise ValueError("Determinant positivity")
        live=tuple(point);det=ring(0)
        for order in permutations(range(len(live))):
            inv=sum(order[s]>order[t] for s in range(len(live)) for t in range(s+1,len(live)))
            term=ring((-1)**inv)
            for row,col in enumerate(order):term=term*(-B[live[row]][live[col]])
            det=det+term
        equal("determinant "+str(support),det,den)
        for row in range(6):
            value=r[row]*den+sum((B[row][col]*x for col,x in point.items()),ring(0))
            equal(f"face {support} growth {row+1}",value,ring(0) if row in point else growth[support][row])
    N=G*H*J*V+(c-1)*(a-1)*(H*DB-K*DA)*k*T0*F
    cleared=G*R*H*J*V+(c-1)*(a-1)*(H*DB-K*DA)*(V-U)*T0*F
    equal("weight gap clearing",cleared,R*N)
    # p=(f+m)/T0, w=m/(f+m), hence 0<w<1 and t=1+(a-1)w>1.
    t=1+(a-1)*w
    Ga=P+p*t*(j+c*k); Va=1+i+j*p+k*(h-g+ell*c*p)
    Hs=DA+c*p*t*W;Ks=DB+c*p*w*DB-c*p*(1-w)*Z
    Ls=Hs*DB-Ks*DA;rho=h-c*p*t*(1-S)
    Fcs=c*(1-S)*P+h*(c*k+j)
    def transform(poly):
        q=poly.substitute('f',p*T*(1-w)).substitute('m',p*T*w)
        groups=q.by_degree('d')
        if max(groups)>1:raise ValueError("Unexpected transformation degree")
        return sum((coefficient*(T-1)**power*c**(1-power) for power,coefficient in groups.items()),ring(0))
    for name,old,new in [('G',G,c*T*Ga),('V',V,c*T*Va),
        ('H',H,(c-1)*DA+T*Hs),('K',K,(c-1)*DB+T*Ks),('F',F,Fcs-T*j*rho)]:
        equal("transformed "+name,transform(old),new)
    Htotal=(c-1)*DA+T*Hs;Ktotal=(c-1)*DB+T*Ks;Ftotal=Fcs-T*j*rho
    N0=c*Ga*J*Va*(c-1)*DA+(c-1)*(a-1)*Ls*k*Fcs
    N1=c*Ga*J*Va*Hs-(c-1)*(a-1)*Ls*k*j*rho
    converted=c*(T*Ga)*Htotal*J*(T*Va)+(c-1)*(a-1)*(Htotal*DB-Ktotal*DA)*k*T*Ftotal
    equal("affine gap",converted,T*T*(N0+T*N1))
    B0s=c*(k-j)+j
    equal("positive Fc",Fcs,c*P+c*M+h*B0s)
    equal("positive h minus S",j*(h-S),M+S*(P-j))
    equal("positive P minus j",P-j,1+(a-1)*j+a*I)
    # Remove m by comparing normalized gaps, keeping p unchanged.
    Gm=P+p*(j+c*k);Hm=DA+c*p*W;Km=DB-c*p*Z
    Lm=Hm*DB-Km*DA;rhom=h-c*p*(1-S)
    N1m=c*Gm*J*Va*Hm-(c-1)*(a-1)*Lm*k*j*rhom
    Cpositive=h*(j+c*k)+c*P*(1-S)
    equal("positive m ratio bracket",Cpositive,h*(j+c*(k-j))+c*(P+M))
    equal("positive comparison rho",t*rhom,rho+(t-1)*h)
    equal("m G over rho",Ga*rhom-Gm*rho,p*(t-1)*Cpositive)
    equal("m H comparison",Hs-Hm,c*p*(t-1)*W)
    equal("m K comparison",Ks-Km,c*p*w*(DB+Z))
    equal("m L identity",Ls,(1-w)*Lm-c*p*w*R1*DB)
    equal("m normalized gap comparison",N1*rhom-N1m*rho,
        c*J*Va*(Hs*(Ga*rhom-Gm*rho)+Gm*rho*(Hs-Hm))
        +(c-1)*(a-1)*k*j*rho*rhom*(Lm-Ls))
    # Remove ell by comparison with the old q=0 affine positivity lemma.
    Qv=1+b*S;DBv=Qv+k*h;Zv=I*Qv;Jv=DBv+a*Zv
    Vv=1+i+j*p+k*(h-S);Lv=c*p*(W*DBv+Zv*DA)
    N1v=c*Gm*Jv*Vv*Hm-(c-1)*(a-1)*Lv*k*j*rhom
    equal("ell V comparison",Va-Vv,k*ell*(1+c*p))
    equal("ell ratio determinant",Zv*DB-Z*DBv,k*ell*(DBv+b*h*I))
    equal("ell L ratio",Lv*J-Lm*Jv,c*p*R1*k*ell*(DBv+b*h*I))
    equal("ell normalized gap",N1m*Jv-N1v*J,
        c*Gm*Hm*J*Jv*(Va-Vv)+(c-1)*(a-1)*k*j*rhom*(Lv*J-Lm*Jv))
    # Exact q=0 threshold and compensated-slope identities, valid at q=0.
    Jb=1+a*I
    def threshold(poly):
        groups=poly.by_degree('b')
        if max(groups)>1:raise ValueError("Nonaffine threshold")
        return groups.get(0,ring(0))*M+groups.get(1,ring(0))*DA
    equal("old threshold J",threshold(Jv),h*j*R1)
    equal("old threshold L",threshold(Lv),h*i*R1*c*p*W)
    bracket=c*Gm*Vv*Hm-(c-1)*(a-1)*i*c*p*W*k*rhom
    equal("old threshold N1",threshold(N1v),h*j*R1*bracket)
    E2=c*p*(W+I*DA)
    slope=c*Gm*Vv*Hm*Jb-(c-1)*(a-1)*j*k*rhom*E2
    equal("old affine slope",N1v.by_degree('b').get(1,ring(0)),S*slope)
    equal("old growth comparison",h*Gm,p*Fcs+P*rhom)
    equal("old V comparison",Vv,k*(h-S)+(1+i+j*p))
    equal("old first strict bound",P*(h-S),h*(a-1)*i+h*(1+I)+M)
    equal("old second strict bound",(P-j)*Jb-P*(a-1)*I,P-j+I*Jb)
    equal("old slope cancellation",i*Hm*Jb-j*E2,i*DA*Jb-c*p*I*M*k)
    positive=c*(P*DA+P*M)+h*B0s*DA+c*p*(c*P*W+c*M*(j+k)+h*B0s*W)
    equal("old positive slope remainder",Fcs*Hm-rhom*k*M*c,positive)
    # Relabelling and mask encoding are independently checked.
    sign=[['-' if r==s else '0' for s in range(6)] for r in range(6)]
    for rr,cc,ss in [(0,5,'+'),(1,4,'-'),(2,3,'+'),(3,0,'-'),(3,2,'-'),(3,5,'-'),
                      (4,1,'+'),(4,2,'+'),(4,5,'-'),(5,0,'-'),(5,3,'+'),(5,4,'+')]:
        sign[OLD_TO_CANONICAL[rr]][OLD_TO_CANONICAL[cc]]=ss
    pattern='/'.join(''.join(row) for row in sign)
    support=negative=0
    for rr in range(6):
        for cc in range(6):
            if rr!=cc and sign[rr][cc]!='0':
                support|=1<<(6*cc+rr)
                if sign[rr][cc]=='-':negative|=1<<(6*cc+rr)
    if pattern!=PATTERN or (support,negative)!=KEY:raise ValueError("Pattern mismatch")
    return {"status":"PASS","key":[hex(v) for v in KEY],"principal_determinants":5,
        "resident_growth_identities":30,"other_identities":len(checked)-35,
        "total_identities":len(checked),"identities":checked,"arithmetic":"integer polynomial dictionaries",
        "proof_scope":"The identities and written inequalities exclude only the guarded five-support mixture; full-class root coverage is separate."}

def moved(s):
    return sum(1<<OLD_TO_CANONICAL[i] for i in range(6) if s>>i&1)

def excludes(key,active,record):
    if not isinstance(key,tuple) or len(key)!=2 or any(type(x) is not int for x in key):return False
    if key!=KEY or not isinstance(active,(tuple,list)) or any(type(x) is not int for x in active) or tuple(active)!=ACTIVE:return False
    if not isinstance(record,(tuple,list)) or len(record)!=3:return False
    scope,high,low=record
    if type(scope) is not int or not 0<=scope<1<<64:return False
    if any(not isinstance(v,(tuple,list)) or len(v)!=6 for v in (high,low)):return False
    if any(type(x) is not int or not 0<=x<1<<64 for v in (high,low) for x in v):return False
    if any(a&b for a,b in zip(high,low)):return False
    if any(not(scope>>s&1) for s in active):return False
    if any(not(high[i]>>(s^(1<<i))&1) for s in active for i in range(6) if s>>i&1):return False
    if any(not(high[OLD_TO_CANONICAL[i]]>>moved(s)&1) for i,s in HIGH):return False
    if any(not(low[OLD_TO_CANONICAL[i]]>>moved(s)&1) for i,s in LOW):return False
    verify()
    return True

if __name__=="__main__":
    result=verify();result["source_sha256"]=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    Path(__file__).with_suffix(".json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(result,indent=2))

