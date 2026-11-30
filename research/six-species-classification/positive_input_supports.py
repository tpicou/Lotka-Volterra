"""Guarded positive-input five-support exclusion; exact identities and sums.

The complete inequality argument is in POSITIVE-PROOF.md. This module does
not enumerate roots or assert completion of the signed class.
"""
from functools import lru_cache
from itertools import permutations
from pathlib import Path
import json,sys
PUBLIC=Path(__file__).resolve().parent
sys.path.insert(0,str(PUBLIC))
from exact_polynomials import Ring

KEY=(0x7298a2210,0x601020200)
PATTERN='-000-0/0-++00/00-00+/0-0-+-/+000--/00-++-'
PERMUTATION=(2,0,1,3,4,5)
SUPPORTS=((12,28,41,49,50),(14,28,41,49,50),(12,14,28,41,49,50))
HIGH=((0,50),(2,41),(3,49),(5,28))
LOW=((1,49),)


def expressions(values, extra_loss=0):
    a,b,c,d,e,f,g,h,i,j,k,l=values
    # With the extra row-3 loss, x0=x5=0 at sources and G0=0 at terminals 41,49.
    source_f = f + extra_loss
    terminal_f = f + a*extra_loss
    P=1+a*i;Q=1+b*g;T=1+c*d;D=P+j*terminal_f;DA=P+k*h;DB=Q+k*h
    r5=1-g+h;C=j*(d-e)-k;W=j+k*g
    U=T*(1+i-k)+j*(source_f-e+d*l);L=k*T+j*e;V=U+L*r5
    F=D*(1-g)-h*C;G=D+c*((d-e)*P+terminal_f*k)+a*l*C
    H=(1+d)*DA+e*(h*j-g*P)+terminal_f*W;J=DB+a*(i-j)*Q
    K=(1+d)*DB-(e*h+terminal_f*Q)*(i-j)
    residents={
        12:{2:1+c*(d-e+source_f)-l,3:T-e+source_f+d*l},
        14:{1:(1+b)*T,2:1+c*(d-e+source_f)-l,3:T-e+source_f+d*l},
        28:{2:1+c*(d-e+source_f)-l+c*e*r5,3:T-e+source_f+d*l+e*r5,4:T*r5},
        41:{0:D+a*C,3:D+(d-e)*P+terminal_f*k,5:D+C},
        49:{0:DA-a*W,4:DA+h*j-g*P,5:DA-W},
        50:{1:DB+b*h*(i-j),4:DB-h*(i-j),5:DB+(i-j)*Q}}
    den={12:T,14:T,28:T,41:D,49:DA,50:DB}
    growth={12:{0:(1-a)*T,1:(1+b)*T,4:r5*T,5:U},
        14:{0:(1-a)*T,4:(r5+g*(1+b))*T,5:U},
        28:{0:(1-a)*T,1:(1+b-b*r5)*T,5:V},
        41:{1:(1+b)*D,2:G,4:F},
        49:{1:DA-b*(h*j-g*P),2:(1-c)*DA-a*l*W,3:H},
        50:{0:J,2:(1-c-l)*DB,3:K+extra_loss*J}}
    matrix=[[-1,0,0,0,0,a],[0,-1,0,0,-b,0],[l,0,-1,c,0,0],
            [-extra_loss,0,-d,-1,e,-f],[0,g,0,0,-1,-h],[-i,0,0,j,k,-1]]
    return dict(P=P,Q=Q,T=T,D=D,DA=DA,DB=DB,r5=r5,C=C,W=W,U=U,L=L,V=V,
                F=F,G=G,H=H,J=J,K=K,residents=residents,den=den,growth=growth,matrix=matrix)


def positive_polynomials():
    """Cleared numerators of the three margins in positive coordinates."""
    ring=Ring(('A','I','j','g','M','u','v','z','r'))
    A,I,j,g,M,u,v,z,r=[ring.variable(n) for n in ring.names]
    a=1+A;P=1+a*(j+I);cn=r*(1+z);rd=1+r
    kn=cn*(1+I+u)+j*(v+z)*rd;hn=M+g*P
    an=cn*P+a*j*(1+z)
    zn=hn*(j*rd+kn)+j*(1-g)*an
    dan=P*j*cn+kn*hn;wn=j*cn+kn*g
    return {
      'd_margin':zn*dan-j*cn*kn*M*hn,
      'f_margin':zn*wn+j*cn*kn*M*(1-g),
      'constant_margin':zn*dan+kn*M*(hn*kn+P*(1-g)*j*cn)}


@lru_cache(maxsize=2)
def verify(extra_input=False):
    """Replay the original chart or its additional row-3 loss in H03."""
    names = tuple('abcdefghijkl') + ('u','v','t')
    ring = Ring(names + (('loss',) if extra_input else ()))
    a,b,c,d,e,f,g,h,i,j,k,l,u,v,t=map(ring.variable,names)
    loss = ring.variable('loss') if extra_input else 0
    checked=[]
    def identity(name,value):
        if value.terms:raise ValueError('Failed positive-input identity: '+name)
        checked.append(name)
    x=expressions((a,b,c,d,e,f,g,h,i,j,k,l),loss);B=x['matrix']
    rates=[-sum(row,ring(0)) for row in B]
    for support,point in x['residents'].items():
        den=x['den'][support];live=tuple(point);det=ring(0)
        if not den.terms or any(n<=0 for n in den.terms.values()):raise ValueError('Nonpositive determinant')
        for order in permutations(range(len(live))):
            inv=sum(order[r]>order[s] for r in range(len(order)) for s in range(r+1,len(order)))
            term=ring((-1)**inv)
            for row,col in enumerate(order):term*=(-B[live[row]][live[col]])
            det+=term
        identity(f'determinant {support}',det-den)
        for row in range(6):
            value=rates[row]*den+sum((B[row][col]*n for col,n in point.items()),ring(0))
            identity(f'face {support} row {row+1}',value-(ring(0) if row in point else x['growth'][support][row]))
    identity('ordering C49<C50',(c-1+l)*x['DA']-((c-1)*x['DA']+a*l*x['W'])-l*(x['DA']-a*x['W']))

    # Actual positive coordinates on face12, and the row6 saturation slack.
    I=i-j;ell=1+c*(t-1)-v;kk=1+I+j*t+u
    physical_f = e+t-1+d*(v-1)-loss
    ff = physical_f + a*loss
    x=expressions((a,b,c,d,e,physical_f,g,h,i,j,kk,ell),loss)
    P,Q,T,D,DA,DB,W,U,L,V,F,G,H,J,K=[x[n] for n in ('P','Q','T','D','DA','DB','W','U','L','V','F','G','H','J','K')]
    identity('resident coordinate v',x['residents'][12][2]-T*v)
    identity('resident coordinate t',x['residents'][12][3]-T*t)
    identity('row6 slack',U+T*u)
    M=h*j-g*P;R=DA-a*W;z=c-1+ell;AA=c*P+a*j*ell
    Z=h*(j+c*kk)+(1-g)*AA;Jb=1+a*I;E=e*M+ff*W;BB=W+kk*M
    S0=j*(1+a*I)+a*j*j*v+c*(1+(a-1)*j+(a+1)*I+a*I*I+P*u+j*t*(1+a*I))
    identity('positive Z numerator',j*Z-M*(j+c*kk)-j*AA-g*S0)
    identity('growth compensation',h*j*G+AA*F-D*Z)
    identity('h-ag',j*(h-a*g)-M-g*(1+a*I))
    identity('P comparison',P*(h-g)-h*(a-1)*i-h*(1+I)-M)
    deltaA=AA*(h-g)-h*(a-1)*(c*i+ell*j)
    identity('positive deltaA',deltaA-c*(h*(1+I)+M)-j*ell*(h-a*g))
    deltaJ=(h-g)*Jb-h*(a-1)*I
    identity('positive deltaJ',deltaJ-(h-a*g)*(1+I)-g*(a-1))
    deltaV=V-L*(h-g)
    identity('positive deltaV',deltaV-T*(1+I+j*t)-j*e)
    identity('H decomposition',H-(1+d)*DA-E)
    identity('threshold B',BB-j*DA+a*i*W)
    identity('threshold B2',BB+I*DA-i*R)
    A49=(c-1)*DA+a*ell*W
    Nplus=G*H*J*V+(a-1)*L*F*(z*H*DB-A49*K)
    Nminus=G*J*V+z*(a-1)*DB*L*F
    w=-F
    # Complete positive decomposition of the C49<=0 necessary gap.
    minus_sum=h*j*G*J*deltaV+L*(D*Z*J*(h-g)+w*(deltaA*J+h*(a-1)*((c*I+j)*J+j*z*(J-DB))))
    identity('negative C49 positive gap',h*j*Nminus-minus_sum)
    def threshold(poly):
        parts=poly.by_degree('b')
        if max(parts)>1:raise ValueError('Expected affine b dependence')
        return parts.get(0,ring(0))*M+parts.get(1,ring(0))*DA
    Bthreshold=((c-1)*i+ell*j)*E+ell*(1+d)*BB
    base=j*G*H*V+(a-1)*L*F*Bthreshold
    identity('threshold Nplus',threshold(Nplus)-h*R*base)
    base_positive=i*E+(1+d)*(c*i*DA+a*i*ell*W)
    identity('threshold remaining gap',(c*i+ell*j)*H-Bthreshold-base_positive)
    base_sum=h*j*G*H*deltaV+L*(D*Z*H*(h-g)+w*deltaA*H+w*h*(a-1)*base_positive)
    identity('threshold positive decomposition',h*base-base_sum)
    Y=z*H-A49*(1+d-ff*I)
    slope=G*H*V*Jb+(a-1)*L*F*Y
    identity('Nplus slope',Nplus.by_degree('b').get(1,ring(0))-g*slope)
    X=(c*i+ell*j)*H*Jb-j*Y
    D1=c*i*DA*Jb+a*ell*j*(I*DA+W)
    Y1=c*I*P+j+a*ell*j*I
    Xpositive=(1+d)*D1+e*M*Y1+ff*(j*W+j*I*DA)
    identity('slope cancellation',X+c*I*kk*M*ff-Xpositive)
    dmargin=Z*DA-c*kk*M*h
    fmargin=Z*W+c*kk*M*(1-g)
    cmargin=j*Z*DA+c*kk*M*(h*kk+P*(1-g))
    Rstar=j*Z*H+c*kk*M*F
    identity('positive remainder margins',Rstar-j*d*dmargin-j*e*M*(Z+c*kk*h)-j*ff*fmargin-cmargin)
    slope_sum=h*j*G*H*Jb*deltaV+L*(D*Z*H*deltaJ+h*(a-1)*I*(P*Z*H+ff*Rstar)
                   +w*h*(a-1)*Xpositive+w*deltaA*H*Jb)
    identity('slope positive decomposition',h*j*slope-slope_sum)

    # Three sparse integer certificates after z=c+ell-1 and r=c/ell.
    polys=positive_polynomials();certificates={}
    expected={'d_margin':1306,'f_margin':411,'constant_margin':1314}
    for name,poly in polys.items():
        if len(poly.terms)!=expected[name] or any(n<=0 for n in poly.terms.values()):
            raise ValueError('Positive polynomial certificate failed: '+name)
        certificates[name]=dict(terms=len(poly.terms),minimum_coefficient=min(poly.terms.values()),sha256=poly.fingerprint())
    base='-0000+/0-00-0/+0-+00/00--+-/0+00--/-00++-'.split('/')
    moved=[['0']*6 for _ in range(6)]
    for row in range(6):
        for col in range(6):moved[PERMUTATION[row]][PERMUTATION[col]]=base[row][col]
    if '/'.join(map(''.join,moved))!=PATTERN:raise ValueError('Wrong canonical relabelling')
    return dict(principal_determinants=6,face_equations=36,other_identities=len(checked)-42,
                identities=checked,positive_polynomials=certificates,
                total_positive_terms=sum(r['terms'] for r in certificates.values()),
                arithmetic='exact integer polynomial dictionaries')


def excludes(key,active,record):
    """Only the proved positive, feasible selector and four-high/one-low guards."""
    if type(key) is not tuple or len(key)!=2 or any(type(x) is not int for x in key) or key!=KEY:return False
    if not isinstance(active,(tuple,list)) or any(type(x) is not int or not 1<=x<63 for x in active):return False
    if tuple(active)!=tuple(sorted(set(active))):return False
    if not isinstance(record,(tuple,list)) or len(record)!=3:return False
    scope,high,low=record
    if type(scope) is not int or not 0<=scope<2**64:return False
    if any(not isinstance(v,(tuple,list)) or len(v)!=6 for v in (high,low)):return False
    if any(type(x) is not int or not 0<=x<2**64 for v in (high,low) for x in v):return False
    if any(x&y for x,y in zip(high,low)):return False
    def moved(s):return sum(1<<PERMUTATION[i] for i in range(6) if s>>i&1)
    original=tuple(sorted(sum(1<<i for i in range(6) if s>>PERMUTATION[i]&1) for s in active))
    if original not in SUPPORTS:return False
    if any(not(scope>>s&1) for s in active):return False
    if any(not(high[i]>>(s^(1<<i))&1) for s in active for i in range(6) if s>>i&1):return False
    if any(not(high[PERMUTATION[i]]>>moved(s)&1) for i,s in HIGH):return False
    if any(not(low[PERMUTATION[i]]>>moved(s)&1) for i,s in LOW):return False
    verify();return True


if __name__=='__main__':
    result=verify()
    (Path(__file__).resolve().parent/'positive-exact-certificate.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))
