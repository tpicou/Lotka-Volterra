"""Literal-matrix polynomial identities for the complete distinct-face proof."""
from pathlib import Path
from itertools import permutations
import sys
PUBLIC=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(PUBLIC))
from exact_polynomials import Ring

def verify_algebra():
    ring=Ring(('a','b','c','d','e','f','g','h','i','j','k','ell','m','n','t','p'))
    a,b,c,d,e,f,g,h,i,j,k,ell,m,n,t,p=[ring.variable(z) for z in ring.names]
    a0=a+n+t;d0=d+m;K=k+p;P=1+b*k;Q=1+c*h;L=i+f*j;R=1+d*L
    VD=1+ell*(e*f+g);T=a0*k+ell+p;S0=d0*P+e*T;S=i+j*(f+g);q=i-j;VB=h+e*L+g*j
    M=[[-1,a,0,t,n,-b],[0,-1,0,0,c,0],[0,m,-1,0,d,e],
       [0,0,-f,-1,0,-g],[0,-h,-i,j,-1,0],[k,p,0,ell,0,-1]]
    M=[[ring(x) if type(x) is int else x for x in row] for row in M]
    r=[-sum(row,ring(0)) for row in M]
    den={26:Q,28:R,37:P,44:VD,50:Q,51:P*Q}
    res={26:{1:Q+c*S,3:Q*(1+f+g),4:Q+S},
         28:{2:1-e-m+d*S+d*h,3:1+g+e*f+d*i+d*g*i+d*f*j-d*f*h+f*m,4:R+VB+m*L},
         37:{0:P-a0+b*(ell+p),2:P-S0,5:P-T},
         44:{2:(1-d0)*(1+ell*g)+e*ell*f-e*K,3:VD+d0*f+K*(e*f+g),5:VD+d0*ell*f-K},
         50:{1:Q+c*q,4:Q+q,5:Q*(1-k-ell)+p*c*q}}
    A0=(1+b)*Q+(a*c+n)*S+t*(f+g)*Q
    A2=(e-1)*Q-(d+c*m)*S
    A5=Q*(1-k+ell*(f+g))+p*c*S
    B0=(1-a+b)*R+t*(res[28][3]-R)+n*(res[28][4]-R)
    B1=R+c*(VB+m*L)
    B5=K-1-ell*(g+e*f)+d*(K-1-ell*g)*i+d*f*(K-1)*j+ell*d*f*h-ell*f*m
    C3=P+f*S0+g*T;C4=P*(j-h-1)-i*S0
    D0old=(a0-1)*VD+b*d0*ell*f-b*K
    D0=D0old-t*res[44][3]
    Li=d0*(1+ell*g)+e*K;Lj=f*(d0+e*K)+g*K
    D4=VD*(1+h)+Li*i+Lj*j
    F0=(P-t+b*ell)*Q+(a*c+n-b*p*c)*q
    F2=Q*(1-e*(k+ell))+(d+c*m+e*p*c)*q
    F3=g*p*c*q-Q*(1+f+g*(k+ell))
    E2=Q*(P-e*(ell+k*t))+(d+c*m)*P*q+e*(k*(a*c+n)+p*c)*q
    E3=g*(k*(a*c+n)+p*c)*q-Q*(P*(1+f)+g*(ell+k*t))
    res[51]={0:F0,1:P*(Q+c*q),4:P*(Q+q),
             5:P*Q-(ell+k*t)*Q+(k*(a*c+n)+p*c)*q}
    growth={26:{0:A0,2:-A2,5:A5},28:{0:B0,1:B1,5:-B5},
      37:{1:-(c-1)*P,3:C3,4:-C4},44:{0:-D0,1:-(c-1)*VD,4:D4},
      50:{0:F0,2:F2,3:-F3},51:{2:E2,3:-E3}}
    checks=[]
    def equal(name,left,right=0):
        if (left-right).terms:raise ValueError('Identity failed: '+name)
        checks.append(name)
    for support,point in res.items():
        live=tuple(point);det=ring(0)
        for order in permutations(range(len(live))):
            inv=sum(order[x]>order[y] for x in range(len(live)) for y in range(x+1,len(live)))
            term=ring((-1)**inv)
            for row,col in enumerate(order):term=term*(-M[live[row]][live[col]])
            det=det+term
        equal(f'actual determinant {support}',det,den[support])
        if any(c<=0 for c in den[support].terms.values()) or not den[support].terms:
            raise ValueError('Positive denominator lost')
        for row in range(6):
            equal(f'actual growth {support}:{row}',r[row]*den[support]+sum((M[row][col]*v for col,v in point.items()),ring(0)),growth[support].get(row,ring(0)))
    H=e*(a*c+n)+b*(d+c*m)
    equal('compensated source',e*(F2*A0+A2*F0),(e+b)*(F2+A2)*Q+H*(F2*S+A2*q)+e*t*((f+g)*F2-A2)*Q)
    equal('source growth ratio',g*F2-e*F3,Q*(g+e*(1+f))+g*(d+c*m)*q)
    equal('A2 upper bound',(e-1)*Q-A2,(d+c*m)*S)
    equal('F3 forces q',F3,g*p*c*q-Q*(1+f+g*(k+ell)))
    equal('D2 physical source budget',e*(1-K+ell*(f+g)),res[44][2]+(e-1+d0)*(1+ell*g))
    v0=1-K+ell*(g+e*f);zeta=K-1-ell*g;omega=(1+f)*(K-1)-ell*g
    Z=zeta*q+omega*j+ell*f*h
    equal('positive cone constant',v0,1-K+ell*(f+g)+ell*f*(e-1))
    equal('actual B5 cone',B5,-v0+d*Z-ell*f*m)
    equal('cone zeta sign',(1+f)*zeta,omega-ell*g*f)
    equal('C2 physical budget',res[37][2],(1-d0)*P-e*T)
    equal('C4 h budget',C4,P*(j-h-1)-i*S0)
    equal('D0 actual to formal',D0old-D0,t*res[44][3])
    U=(e+b)*C3*VD+g*(e-1)*D0old*P
    V=(e+b)*C3*Li+g*(e-1)*D0old*S0
    W=(e+b)*C3*Lj-g*(e-1)*D0old*P
    formal=(e+b)*C3*D4-g*(e-1)*C4*D0old
    actual=(e+b)*C3*D4-g*(e-1)*C4*D0
    equal('H50 coefficient decomposition',formal,U*(1+h)+V*q+(V+W)*j)
    equal('H50 actual improvement',actual-formal,g*(e-1)*C4*t*res[44][3])
    equal('physical population comparison',e*k*D0old,P*res[44][2]-VD*res[37][2]-e*ell*res[44][3])
    equal('E51 source ratio',g*E2-e*E3,P*(Q*(g+e*(1+f))+g*(d+c*m)*q))
    equal('E51 positive loss forces q',E3,g*(k*(a*c+n)+p*c)*q-Q*(P*(1+f)+g*(ell+k*t)))
    equal('A0 strict lower bound',A0-(1+b)*Q,(a*c+n)*S+t*(f+g)*Q)
    equal('E51 physical zero coordinate',res[51][0],F0)
    equal('inserted species increases five',res[51][5]-P*res[50][5],k*F0)
    equal('E2 insertion',E2-P*F2,e*k*F0)
    equal('E3 insertion',E3-P*F3,g*k*F0)
    equal('strict insertion ratio',F2*E3-F3*E2,k*F0*(g*F2-e*F3))
    return dict(status='PASS',identity_count=len(checks),identities=checks)
