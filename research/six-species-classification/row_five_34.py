"""Exact local certificate for the 34e8 five-support exclusion.

No CAS/SMT is used. Written inequalities are in CASE34-PROOF.md.
Full class root coverage is a separate obligation.
"""
from pathlib import Path
from itertools import permutations
import hashlib,json,sys
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from exact_polynomials import Ring
KEY=(0x34e8b0220,0x304080020)
OLD_TO_CANONICAL=(0,1,4,2,3,5)
ACTIVE=(20,28,37,41,42)
OLD_ACTIVE=(12,28,41,49,50)
REQUIRED_HIGH=((0,50),(2,41),(3,49),(5,28))
REQUIRED_LOW=((1,49),)

def verify():
    ring=Ring(('a','b','c','d','f','g','h','i','j','k','ell','s','T','p','z'))
    a,b,c,d,f,g,h,i,j,k,ell,s,T,p,z=[ring.variable(x) for x in ring.names]
    A=a-1;C=c-1;P=1+a*i;Q=1+b*g;T0=1+c*d;D41=P+j*f;D=P+k*h;DB=Q+k*h
    S=g+ell;I=i-j;W=j+k*S;M=h*j-S*P;E=ell+g*s;Z=Q*I-k*E
    R=T0*(1-g+h)+ell*c*f;U=T0*(1+i-k)+j*f;V=U+k*R
    F=(1-S)*D41-h*(j*d-k);G=D41+c*(d*P+f*k)
    H=(1+d)*D+f*W;J=DB+a*Z;K=(1+d)*DB-f*Z
    ds=(s-1)*D+b*M;R1=D-a*W
    B=[[-1,0,0,0,0,a],[0,-1,s,0,-b,0],[0,0,-1,c,0,0],
       [0,0,-d,-1,0,-f],[0,g,ell,0,-1,-h],[-i,0,0,j,k,-1]]
    r=[-sum(row,ring(0)) for row in B]
    residents={12:{2:T0+c*f,3:T0+f},28:{2:T0+c*f,3:T0+f,4:R},
      41:{0:D41+a*(j*d-k),3:D41+d*P+f*k,5:D41+j*d-k},
      49:{0:R1,4:D+M,5:D-W},
      50:{1:(1-s)*DB+b*(E+h*I),4:DB-E-h*I,5:DB+Z}}
    growth={12:{0:(1-a)*T0,1:(1+b)*T0+s*c*f,4:R,5:U},
      28:{0:(1-a)*T0,1:(1+b)*T0+s*c*f-b*R,5:V},
      41:{1:(1+b-s)*D41,2:G,4:F},
      49:{1:-ds,2:(1-c)*D,3:H},50:{0:J,2:(1-c)*DB,3:K}}
    den={12:T0,28:T0,41:D41,49:D,50:DB};identities=[]
    def equal(name,left,right=0):
        if (left-right).terms:raise ValueError('Failed identity: '+name)
        identities.append(name)
    for support,point in residents.items():
        denominator=den[support]
        if any(v<=0 for v in denominator.terms.values()):raise ValueError('Nonpositive determinant coefficient')
        live=tuple(point); determinant=ring(0)
        for order in permutations(range(len(live))):
            inversion=sum(order[t]>order[u] for t in range(len(live)) for u in range(t+1,len(live)))
            product=ring((-1)**inversion)
            for row,col in enumerate(order):product=product*(-B[live[row]][live[col]])
            determinant=determinant+product
        equal('determinant '+str(support),determinant,denominator)
        for row in range(6):
            actual=r[row]*denominator+sum((B[row][col]*value for col,value in point.items()),ring(0))
            equal(f'face {support}, growth {row+1}',actual,ring(0) if row in point else growth[support][row])
    N=G*H*J*V+C*A*(H*DB-K*D)*k*T0*F
    cleared=G*R*H*J*V+F*C*A*(H*DB-K*D)*(V-U)*T0
    equal('weight gap clearing',cleared,R*N)
    Ga=P+p*(j+c*k);Va=1+i+k*(h-g)+p*j+k*ell*c*p
    Hs=D+c*p*W;Ks=DB-c*p*Z;Ls=Hs*DB-Ks*D
    Fcs=c*(1-S)*P+h*(c*k+j);rhos=h-c*p*(1-S)
    def transform(poly):
        groups=poly.substitute('f',p*T).by_degree('d')
        if max(groups)!=1:raise ValueError('Unexpected transformation degree')
        return sum((coefficient*(T-1)**power*c**(1-power) for power,coefficient in groups.items()),ring(0))
    for name,old,new in [('G',G,c*T*Ga),('V',V,c*T*Va),
       ('H',H,C*D+T*Hs),('K',K,C*DB+T*Ks),('F',F,Fcs-T*j*rhos)]:
        equal('affine transform '+name,transform(old),new)
    Htotal=C*D+T*Hs;Ktotal=C*DB+T*Ks;Ftotal=Fcs-T*j*rhos
    N0=c*Ga*J*Va*C*D+C*A*Ls*k*Fcs
    N1=c*Ga*J*Va*Hs-C*A*Ls*k*j*rhos
    converted=c*(T*Ga)*Htotal*J*(T*Va)+C*A*(Htotal*DB-Ktotal*D)*k*T*Ftotal
    equal('affine gap reduction',converted,T*T*(N0+T*N1))
    equal('M-free positive Fc',Fcs,c*R1+c*a*j+c*S*(a*k-P)+h*j)
    equal('direct universal ratio comparison',c*p*i*D*J-P*Ls,c*p*k*(h*i*R1+g*ds))
    Vbase=1+i+j*p+k*h;Vv=Vbase-k*S
    equal('actual V improvement',Va-Vv,k*ell*(1+c*p))
    gapc=P*Ga*Va*Hs-C*A*k*j*rhos*p*i*D
    qpoly=P*Ga*(Vbase-k*z)*(D+c*p*(j+k*z))-C*A*k*j*p*i*D*(h-c*p+c*p*z)
    qactual=qpoly.substitute('z',S)
    equal('actual reduced gap improvement',gapc-qactual,P*Ga*k*ell*(1+c*p)*Hs)
    equal('N1 positive combination',P*N1,c*J*gapc+C*A*k*j*rhos*(c*p*i*D*J-P*Ls))
    groups=qpoly.by_degree('z')
    if max(groups)!=2:raise ValueError('Expected quadratic interval polynomial')
    equal('strict quadratic concavity',groups[2],-P*Ga*c*p*k*k)
    Bnd=D-a*j;scale=a*k
    q0=groups[0]
    q0positive=P*Ga*(1+i+j*p)*(D+c*p*j)+k*h*(D*(P*Ga-C*A*j*p*i)+P*Ga*c*p*j)+c*C*A*k*j*p*p*i*D
    equal('lower endpoint',q0,q0positive)
    endpoint=(a+c*p)*P*Ga*(A+a*j*(1+p))+A*k*h*(a+c*p)*(P*Ga-a*C*j*p*i)+a*C*A*j*p*i*c*p*(a*j+a*k-P)
    qhscaled=sum((coefficient*Bnd**degree*scale**(2-degree) for degree,coefficient in groups.items()),ring(0))
    equal('upper endpoint',qhscaled,k*k*D*endpoint)
    equal('first positive endpoint bracket',P*Ga-C*A*j*p*i,
          P*P+p*(P*j+c*(P*k-A*j*i)+A*j*i))
    equal('second positive endpoint bracket',P*Ga-a*C*j*p*i,
          P*P+p*(P*j+c*(P*k-a*j*i)+a*j*i))
    equal('first inner positive bracket',P*k-A*j*i,k+i*(a*(k-j)+j))
    equal('second inner positive bracket',P*k-a*j*i,k+a*i*(k-j))
    y=scale*S
    equal('exact interval interpolation',Bnd*scale*scale*qactual-(Bnd-y)*scale*scale*q0-y*qhscaled,
          P*Ga*c*p*k*k*Bnd*y*(Bnd-y))
    return dict(key=[hex(v) for v in KEY],old_to_canonical=OLD_TO_CANONICAL,
      principal_determinants=5,resident_growth_identities=30,total_identities=len(identities),identities=identities,
      arithmetic='exact integer polynomial dictionaries; no assert statements',
      logical_limit='Written positivity proof plus these identities excludes the guarded core. Full root/selector replay separate.')

if __name__=='__main__':
    result=verify();result['source_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))
