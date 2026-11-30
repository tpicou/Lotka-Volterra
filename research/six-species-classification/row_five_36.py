"""Exact polynomial identities for the 36c8 five-support transfer.

Run with Python -O -B. No CAS or solver is used by this verifier.
The written positivity proof is CASE36-PROOF.md; this is its algebraic replay.
"""
from pathlib import Path
from itertools import permutations
import hashlib,json,sys
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from exact_polynomials import Ring

KEY=(0x36c8b0220,0x304080020)
OLD_TO_CANONICAL=(0,1,4,2,3,5)
ACTIVE=(20,28,37,41,42)
OLD_ACTIVE=(12,28,41,49,50)
REQUIRED_HIGH=((0,50),(2,41),(3,49),(5,28))
REQUIRED_LOW=((1,49),)

def verify():
    names=('a','b','c','d','f','g','h','i','j','k','ell','n','T','p')
    ring=Ring(names)
    a,b,c,d,f,g,h,i,j,k,ell,n,T,p=[ring.variable(x) for x in names]
    P=1+a*i; Q=1+b*g; T0=1+c*d; D41=P+j*f; D=P+k*h; DB=Q+k*h
    gp=g+ell; jp=j+n; I=i-jp; W=jp+k*gp; M=h*jp-gp*P; Z=Q*I-k*ell
    R=T0*(1-g+h)+ell*c*f
    U=T0*(1+i-k)+(j+n*c)*f; V=U+k*R
    F=(1-gp)*D41-h*(j*d-k-n)
    G=D41+c*(d*P+f*(k+n))
    H=(1+d)*D+f*W; J=DB+a*Z; K=(1+d)*DB-f*Z
    B=[[-1,0,0,0,0,a],[0,-1,0,0,-b,0],[0,0,-1,c,0,0],
       [0,0,-d,-1,0,-f],[0,g,ell,0,-1,-h],[-i,0,n,j,k,-1]]
    r=[-sum(row,ring(0)) for row in B]
    residents={12:{2:T0+c*f,3:T0+f},28:{2:T0+c*f,3:T0+f,4:R},
      41:{0:D41+a*(j*d-k-n),3:D41+d*P+f*(k+n),5:D41+j*d-k-n},
      49:{0:D-a*W,4:D+M,5:D-W},
      50:{1:DB+b*(ell+h*I),4:DB-ell-h*I,5:DB+Z}}
    growth={12:{0:(1-a)*T0,1:(1+b)*T0,4:R,5:U},
      28:{0:(1-a)*T0,1:(1+b)*T0-b*R,5:V},
      41:{1:(1+b)*D41,2:G,4:F},
      49:{1:D-b*M,2:(1-c)*D,3:H},50:{0:J,2:(1-c)*DB,3:K}}
    den={12:T0,28:T0,41:D41,49:D,50:DB}
    identities=[]
    def equal(name,left,right=0):
        if (left-right).terms:raise ValueError('Failed identity: '+name)
        identities.append(name)
    for support,point in residents.items():
        denominator=den[support]
        if any(v<=0 for v in denominator.terms.values()):raise ValueError('Nonpositive determinant coefficient')
        live=tuple(point); determinant=ring(0)
        for order in permutations(range(len(live))):
            inversion=sum(order[t]>order[u] for t in range(len(live)) for u in range(t+1,len(live)))
            prod=ring((-1)**inversion)
            for row,col in enumerate(order):prod=prod*(-B[live[row]][live[col]])
            determinant=determinant+prod
        equal('determinant '+str(support),determinant,denominator)
        for row in range(6):
            actual=r[row]*denominator+sum((B[row][col]*value for col,value in point.items()),ring(0))
            equal(f'face {support}, growth {row+1}',actual,ring(0) if row in point else growth[support][row])
    equal('low growth guard',D-b*M,D*(1+b)-b*(D+M))
    N=G*H*J*V+(c-1)*(a-1)*(H*DB-K*D)*k*T0*F
    cleared=G*R*H*J*V+F*(c-1)*(a-1)*(H*DB-K*D)*(V-U)*T0
    equal('weight gap clearing',cleared,R*N)
    Ga=P+p*(j+c*(k+n)); Va=1+i+k*(h-g)+p*(j+n*c+k*ell*c)
    Hs=D+c*p*W; Ks=DB-c*p*Z; Ls=Hs*DB-Ks*D
    Fcs=c*(1-gp)*P+h*(c*(k+n)+j); rho=h-c*p*(1-gp)
    def transform(poly):
        groups=poly.substitute('f',p*T).by_degree('d');degree=max(groups)
        if degree!=1:raise ValueError('Unexpected transformation degree')
        return sum((coefficient*(T-1)**power*c**(degree-power) for power,coefficient in groups.items()),ring(0))
    for name,old,new in [('G',G,c*T*Ga),('V',V,c*T*Va),
       ('H',H,(c-1)*D+T*Hs),('K',K,(c-1)*DB+T*Ks),('F',F,Fcs-T*j*rho)]:
        equal('affine transform '+name,transform(old),new)
    Htotal=(c-1)*D+T*Hs; Ktotal=(c-1)*DB+T*Ks; Ftotal=Fcs-T*j*rho
    N0=c*Ga*J*Va*(c-1)*D+(c-1)*(a-1)*Ls*k*Fcs
    N1=c*Ga*J*Va*Hs-(c-1)*(a-1)*Ls*k*j*rho
    converted=c*(T*Ga)*Htotal*J*(T*Va)+(c-1)*(a-1)*(Htotal*DB-Ktotal*D)*k*T*Ftotal
    equal('affine gap reduction',converted,T*T*(N0+T*N1))
    Qv=1+b*gp; DBv=Qv+h*k; Zv=Qv*I; Jv=DBv+a*Zv
    Gv=P+p*(jp+c*k); Vv=1+i+k*(h-gp)+jp*p
    Lsv=c*p*(W*DBv+Zv*D); Fcvs=c*(1-gp)*P+h*(c*k+jp)
    N1v=c*Gv*Jv*Vv*Hs-(c-1)*(a-1)*Lsv*k*jp*rho
    R1=D-a*W; Jb=1+a*I; B0s=c*(k-jp)+jp
    equal('virtual G comparison',Ga-Gv,p*n*(c-1))
    equal('virtual V comparison',Va-Vv,k*ell*(1+c*p)+p*n*(c-1))
    equal('virtual Fc comparison',Fcs-Fcvs,h*n*(c-1))
    equal('positive virtual Fc',Fcvs,c*P+c*M+h*B0s)
    equal('positive R1',P*R1,P+a*(i-jp)*P+k*h*P-a*k*gp*P)
    equal('ratio determinant',Zv*DB-Z*DBv,k*ell*(DBv+b*h*I))
    equal('ratio comparison',Lsv*J-Ls*Jv,c*p*R1*k*ell*(DBv+b*h*I))
    equal('normalized gap comparison',N1*Jv-N1v*J,
       c*Hs*J*Jv*(Ga*Va-Gv*Vv)+(c-1)*(a-1)*k*rho*(n*Lsv*J+j*(Lsv*J-Ls*Jv)))
    def threshold(poly):
        groups=poly.by_degree('b')
        if max(groups)>1:raise ValueError('Expected affine b dependence')
        return groups.get(0,ring(0))*M+groups.get(1,ring(0))*D
    equal('virtual threshold J',threshold(Jv),h*jp*R1)
    equal('virtual threshold L',threshold(Lsv),h*i*R1*c*p*W)
    threshold_bracket=c*Gv*Vv*Hs-(c-1)*(a-1)*i*c*p*W*k*rho
    equal('virtual threshold N1',threshold(N1v),h*jp*R1*threshold_bracket)
    E2s=c*p*(W+I*D)
    slope=c*Gv*Vv*Hs*Jb-(c-1)*(a-1)*jp*k*rho*E2s
    equal('virtual affine slope',N1v.by_degree('b').get(1,ring(0)),gp*slope)
    equal('virtual growth comparison',h*Gv,p*Fcvs+P*rho)
    equal('virtual V comparison for slope',Vv,k*(h-gp)+(1+i+jp*p))
    equal('virtual first strict bound',P*(h-gp),h*(a-1)*i+h*(1+I)+M)
    equal('virtual second strict bound',(P-jp)*Jb-P*(a-1)*I,P-jp+I*Jb)
    equal('virtual slope cancellation',i*Hs*Jb-jp*E2s,i*D*Jb-c*p*I*M*k)
    positive=c*(P*D+P*M)+h*B0s*D+c*p*(c*P*W+c*M*(jp+k)+h*B0s*W)
    equal('virtual positive slope remainder',Fcvs*Hs-rho*k*M*c,positive)
    equal('virtual U comparison',(1+i-k+(j+n*c)*p)-(1+i-k+jp*p),n*p*(c-1))
    return dict(key=[hex(v) for v in KEY],old_to_canonical=OLD_TO_CANONICAL,
      principal_determinants=5,resident_growth_identities=30,total_identities=len(identities),
      identities=identities,arithmetic='exact integer polynomial dictionaries; no assert statements',
      logical_limit='Identities support the written positivity argument; full root/selector replay separate.')

if __name__=='__main__':
    result=verify(); result['source_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    destination=Path(__file__).with_suffix('.json')
    destination.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))
