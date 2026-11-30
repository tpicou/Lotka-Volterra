"""Exact five-support reduction for6e2918; full root coverage is separate."""
from functools import lru_cache
import json
from shifted_input_faces import KEY,PATTERN,Ring,algebra,verify as verify_faces
SUPPORTS=((12,28,41,49,50),(14,28,41,49,50),(12,14,28,41,49,50))
HIGH=((0,50),(2,41),(3,49),(5,28));LOW=((1,49),)


@lru_cache(maxsize=1)
def verify():
    faces=verify_faces()
    ring=Ring(tuple('abcdefghijkl')+('T','p'))
    a,b,c,d,e,f,g,h,i,j,k,l,T,p=[ring.variable(n) for n in ring.names]
    _,_,_,x=algebra((a,b,c,d,e,f,g,h,i,j,k,l))
    P=x['P'];Q=x['Q'];DA=x['DA'];DB=x['DB'];s=x['s'];hp=x['hp'];I=x['I']
    W=x['W'];M=x['M'];J=x['J'];Z=x['Z'];R1=DA-a*W;Jb=1+a*I
    G0=P+p*(j+c*k);V0=1+i-k+j*p+k*(1-g+h+e*c*p)
    H0s=DA+c*p*W;K0s=DB-c*p*Z
    Fcs=c*(1-s)*P+h*(j+k*c);F0s=c*(1-s)*p-h
    L0s=H0s*DB-K0s*DA;B0s=c*(k-j)+j;u=k-1-i-j*p
    B=hp*j-e*P;C=hp*W-e*DA
    checked=[]
    def identity(name,value):
        if value.terms:raise ValueError('Incorrect polynomial identity: '+name)
        checked.append(name)
    for name,expected in [('G',c*T*G0),('V',c*T*V0),
                          ('H',(c-1)*DA+T*H0s),('K',(c-1)*DB+T*K0s),
                          ('F',Fcs+T*j*F0s)]:
        groups=x[name].substitute('f',T*p).by_degree('d')
        if max(groups)!=1:raise ValueError('Unexpected transformation degree')
        transformed=sum((value*(T-1)**degree*c**(1-degree) for degree,value in groups.items()),ring(0))
        identity('transformed '+name,transformed-expected)
    G=x['G'];H=x['H'];K=x['K'];F=x['F'];V=x['V'];U=x['U'];R=x['R'];T0=x['T']
    N=G*H*J*V+(c-1)*(a-1)*(H*DB-K*DA)*k*T0*F
    cleared=G*R*H*J*V+(c-1)*(a-1)*(H*DB-K*DA)*(V-U)*T0*F
    identity('positive clearing',cleared-R*N)
    N0s=c*G0*J*V0*(c-1)*DA+(c-1)*(a-1)*L0s*k*Fcs
    N1s=c*G0*J*V0*H0s+(c-1)*(a-1)*L0s*k*j*F0s
    Hs=(c-1)*DA+T*H0s;Ks=(c-1)*DB+T*K0s;Fs=Fcs+T*j*F0s
    transformed=c*(T*G0)*Hs*J*(T*V0)+(c-1)*(a-1)*(Hs*DB-Ks*DA)*k*T*Fs
    identity('affine T gap',transformed-T**2*(N0s+T*N1s))
    identity('positive Fc',Fcs-(c*P+c*M+h*B0s))
    identity('positive B0',B0s-c*(1+I+u+j*p)-j)
    identity('positive threshold B',B-M-g*(P+l*j))
    identity('positive threshold C',C-M-g*(DA+l*W))
    identity('strict threshold ratio',j*C-W*B+e*k*M)
    identity('G comparison',h*G0-p*Fcs+P*F0s)
    identity('V comparison',V0-k*(h-s)-(1+i+j*p+k*e*(1+c*p)))
    identity('first strict comparison',P*(h-s)-h*(a-1)*i-h*(1+I)-M)
    identity('second strict comparison',(P-j)*Jb-P*(a-1)*I-(P-j+I*Jb))
    identity('threshold relation1',W+k*M+I*DA-i*R1)
    identity('threshold relation2',W*Jb+k*M-j*R1)
    def threshold(poly):
        groups=poly.by_degree('b')
        if max(groups)>1:raise ValueError('Expected affine dependence on b')
        return groups.get(0,ring(0))*M+groups.get(1,ring(0))*(DA+l*W)
    identity('threshold Q',threshold(Q)-C)
    identity('threshold J',threshold(J)-B*R1)
    identity('threshold L0',threshold(L0s)-c*p*i*R1*C)
    identity('threshold N1',threshold(N1s)-R1*(c*B*G0*V0*H0s+
             (c-1)*(a-1)*c*p*i*C*k*j*F0s))
    E2s=c*p*(W+I*DA)
    Ss=c*G0*V0*H0s*Jb+(c-1)*(a-1)*j*k*F0s*E2s
    identity('unchanged b slope',N1s.by_degree('b').get(1,ring(0))-g*Ss)
    identity('slope cancellation',i*H0s*Jb-j*E2s-i*DA*Jb+I*M*c*p*k)
    positive=c*(P*DA+P*M)+h*B0s*DA+c*p*(c*P*W+c*M*(j+k)+h*B0s*W)
    identity('positive slope remainder',Fcs*H0s+F0s*k*M*c-positive)
    return dict(faces=faces,additional_identities=checked)


def excludes(key,active,record):
    if not isinstance(key,tuple) or any(type(v) is not int for v in key) or key!=KEY:return False
    if not isinstance(active,(tuple,list)) or any(type(v) is not int for v in active):return False
    if tuple(active) not in SUPPORTS:return False
    if not isinstance(record,(tuple,list)) or len(record)!=3:return False
    scope,high,low=record
    if type(scope) is not int or not 0<=scope<2**64:return False
    if any(not isinstance(flags,(tuple,list)) or len(flags)!=6 for flags in (high,low)):return False
    if any(type(v) is not int or not 0<=v<2**64 for flags in (high,low) for v in flags):return False
    if any(high[row]&low[row] for row in range(6)):return False
    if any(not(scope>>support&1) for support in active):return False
    if any(not(high[row]>>(support^(1<<row))&1) for support in active for row in range(6) if support>>row&1):return False
    if any(not(high[row]>>support&1) for row,support in HIGH):return False
    if any(not(low[row]>>support&1) for row,support in LOW):return False
    verify();return True


if __name__=='__main__':print(json.dumps(verify(),indent=2))
