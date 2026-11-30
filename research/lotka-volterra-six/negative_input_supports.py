"""Exact identities for adding negative old growth4 <- species1 to 66a90.

Indices in the derivation are one-based; all support masks and guard rows
in this implementation are zero-based. Exact analytic certificate; complete coverage is checked separately.
"""
from functools import lru_cache
from itertools import permutations
import json
from exact_polynomials import Ring

KEY=(0x7298a8210,0x601028200)
PATTERN='-000-0/0-0+00/00-00+/0---+-/+000--/00-++-'
PERMUTATION=(2,0,1,3,4,5)
SUPPORTS=((12,28,41,49,50),(14,28,41,49,50),(12,14,28,41,49,50))
HIGH=((0,50),(2,41),(3,49),(5,28))
LOW=((1,49),)


@lru_cache(maxsize=1)
def verify():
    ring=Ring(tuple('abcdefghijkl')+('T','q','p','eta'))
    a,b,c,d,e,f,g,h,i,j,k,l,T,q,p,eta=[ring.variable(name) for name in ring.names]
    P=1+a*i;Q=1+b*g;T0=1+c*d;fp=f+a*l
    D41=P+j*fp;DA=P+k*h;DB=Q+h*k;r5=1-g+h;W=j+k*g
    C=j*(d-e)-k
    U=T0*(1+i-k)+j*(f-e+l);V=U+(k*T0+j*e)*r5
    F=D41*(1-g)-h*C;G=D41+c*((d-e)*P+fp*k)
    H=(1+d)*DA+e*(h*j-g*P)+fp*W
    J=DB+a*(i-j)*Q
    K=(1+d+l)*DB-(e*h+f*Q)*(i-j)
    residents={
        12:{2:1+c*(d-e+f+l),3:T0-e+f+l},
        14:{1:(1+b)*T0,2:1+c*(d-e+f+l),3:T0-e+f+l},
        28:{2:1+c*(d-e+f+l)+c*e*r5,3:T0-e+f+l+e*r5,4:T0*r5},
        41:{0:D41+a*C,3:D41+(d-e)*P+fp*k,5:D41+C},
        49:{0:DA-a*W,4:DA+h*j-g*P,5:DA-W},
        50:{1:DB+b*h*(i-j),4:DB-h*(i-j),5:DB+(i-j)*Q}}
    den={12:T0,14:T0,28:T0,41:D41,49:DA,50:DB}
    growth={
        12:{0:(1-a)*T0,1:(1+b)*T0,4:r5*T0,5:U},
        14:{0:(1-a)*T0,4:(r5+g*(1+b))*T0,5:U},
        28:{0:(1-a)*T0,1:(1+b-b*r5)*T0,5:V},
        41:{1:(1+b)*D41,2:G,4:F},
        49:{1:DA-b*(h*j-g*P),2:(1-c)*DA,3:H},
        50:{0:J,2:(1-c)*DB,3:K}}
    matrix=[[-1,0,0,0,0,a],[0,-1,0,0,-b,0],[0,0,-1,c,0,0],
            [-l,0,-d,-1,e,-f],[0,g,0,0,-1,-h],[-i,0,0,j,k,-1]]
    rates=[-sum(row,ring(0)) for row in matrix];checked=[]
    def identity(name,value):
        if value.terms:raise ValueError('Failed identity: '+name)
        checked.append(name)
    for support,point in residents.items():
        D=den[support];live=tuple(point);det=ring(0)
        if not D.terms or any(v<=0 for v in D.terms.values()):raise ValueError('Nonpositive determinant certificate')
        for order in permutations(range(len(live))):
            inv=sum(order[x]>order[y] for x in range(len(order)) for y in range(x+1,len(order)))
            term=ring((-1)**inv)
            for row,col in enumerate(order):term*=(-matrix[live[row]][live[col]])
            det+=term
        identity(f'determinant {support}',det-D)
        for row in range(6):
            actual=rates[row]*D+sum((matrix[row][col]*v for col,v in point.items()),ring(0))
            identity(f'face {support} growth {row+1}',actual-(ring(0) if row in point else growth[support][row]))
    N=G*H*J*V+(c-1)*(a-1)*(H*DB-K*DA)*(k*T0+j*e)*F
    identity('weight elimination',G*r5*H*J*V+(c-1)*(a-1)*(H*DB-K*DA)*(V-U)*F-r5*N)

    I=i-j;M=h*j-g*P;L=k+j*q;E=q*M+p*W;R1=DA-a*W;Jb=1+a*I
    delta=p-q-(a-1)*eta
    G0=P*(1-c*q)+p*(j+c*k)
    V0=1+i-k+j*delta+L*r5
    H0s=DA+c*E;K0s=DB-c*(q*h+p*Q)*I+c*eta*J
    Fcs=c*(1-g)*P+h*(j+k*c);F0s=c*(1-g)*p+h*(c*q-1)
    L0s=H0s*DB-K0s*DA
    Hs=(c-1)*DA+T*H0s;Ks=(c-1)*DB+T*K0s;Fs=Fcs+T*j*F0s
    def transformed(poly):
        grouped=poly.substitute('e',q*T).substitute('f',(p-a*eta)*T).substitute('l',eta*T).by_degree('d')
        degree=max(grouped)
        return sum((v*(T-1)**n*c**(degree-n) for n,v in grouped.items()),ring(0)),degree
    for name,old,new in [('G',G,c*T*G0),('V',V,c*T*V0),('H',H,Hs),('K',K,Ks),('F',F,Fs)]:
        value,degree=transformed(old)
        if degree!=1:raise ValueError('Unexpected transformation degree')
        identity('transformation '+name,value-new)
    N0s=c*G0*J*V0*(c-1)*DA+(c-1)*(a-1)*L0s*L*Fcs
    N1s=c*G0*J*V0*H0s+(c-1)*(a-1)*L0s*L*j*F0s
    identity('affine T gap',c*(T*G0)*Hs*J*(T*V0)+(c-1)*(a-1)*(Hs*DB-Ks*DA)*(T*L)*Fs-T**2*(N0s+T*N1s))
    B0s=c*(k-j)+j;u=k-1-i-j*delta;v=1+c*delta
    identity('positive B0',B0s-c*(1+I+u)-j*v)
    identity('positive Fc',Fcs-c*P-c*M-h*B0s)
    identity('growth comparison',h*G0-p*Fcs+P*F0s)
    identity('V comparison',V0-L*(h-g)-(1+i+j*(p-(a-1)*eta)))
    identity('positive actual normalized f',p-(a-1)*eta-(p-a*eta)-eta)
    identity('first strict comparison',P*(h-g)-h*(a-1)*i-h*(1+I)-M)
    identity('second strict comparison',(P-j)*Jb-P*(a-1)*I-(P-j+I*Jb))
    identity('threshold identity1',W+k*M+I*DA-i*R1)
    identity('threshold identity2',W*Jb+k*M-j*R1)
    def threshold(poly):
        groups=poly.by_degree('b')
        if max(groups)>1:raise ValueError('Not affine in b')
        return groups.get(0,ring(0))*M+groups.get(1,ring(0))*DA
    identity('threshold J',threshold(J)-h*j*R1)
    identity('threshold L0',threshold(L0s)-h*R1*c*(i*E-eta*j*DA))
    bracket=c*G0*V0*H0s+(c-1)*(a-1)*c*(i*E-eta*j*DA)*L*F0s
    identity('threshold N1',threshold(N1s)-h*j*R1*bracket)
    E2s=c*(E+p*I*DA)
    actualE2s=E2s-c*eta*Jb*DA
    Ss=c*G0*V0*H0s*Jb+(c-1)*(a-1)*j*L*F0s*actualE2s
    identity('b slope',N1s.by_degree('b').get(1,ring(0))-g*Ss)
    identity('slope cancellation',i*H0s*Jb-j*E2s-i*DA*Jb-I*M*c*(P*q-p*k))
    positive=(c*(P*DA+P*M)+h*B0s*DA+c*q*M*(Fcs+c*k*h)
              +c*p*(c*P*W+c*M*(j+k)+h*B0s*W))
    identity('positive slope remainder',Fcs*H0s+F0s*k*M*c-positive)
    base='-0000+/0-00-0/00-+00/-0--+-/0+00--/-00++-'.split('/')
    moved=[['0']*6 for _ in range(6)]
    for row in range(6):
        for col in range(6):moved[PERMUTATION[row]][PERMUTATION[col]]=base[row][col]
    if '/'.join(map(''.join,moved))!=PATTERN:raise ValueError('Wrong canonical relabelling')
    return dict(principal_determinants=6,face_equations=36,other_identities=len(checked)-42,
                identities=checked,arithmetic='exact integer polynomial dictionaries')


def excludes(key,active,record):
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


if __name__=='__main__':print(json.dumps(verify(),indent=2))
