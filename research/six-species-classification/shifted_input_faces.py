"""Exact face equations for6e2918, without a classification claim."""
from functools import lru_cache
from itertools import permutations
import json
from exact_polynomials import Ring
KEY=(0x6e2918420,0x682008020)
PATTERN='-0000+/0-00--/00-+00/00--0-/0++0--/-00++-'


def algebra(values):
    a,b,c,d,e,f,g,h,i,j,k,l=values
    P=1+a*i;Q=1+b*g;T=1+c*d;s=g+e;hp=h+g*l
    D41=P+j*f;DA=P+k*h;DB=Q+k*hp;I=i-j
    W=j+k*s;M=h*j-s*P;R=T*(1-g+h)+e*c*f
    U=T*(1+i-k)+j*f;V=U+k*R
    F=D41*(1-s)-h*(j*d-k);G=D41+c*(d*P+f*k)
    H=(1+d)*DA+f*W;Z=Q*I-k*e;J=DB+a*Z;K=(1+d)*DB-f*Z
    N2=T*(1+b+l)-b*R;N5=R+g*(1+b+l)*T
    residents={
        12:{2:T+c*f,3:T+f},14:{1:(1+b+l)*T,2:T+c*f,3:T+f},
        28:{2:T+c*f,3:T+f,4:R},
        30:{1:N2,2:Q*(T+c*f),3:Q*(T+f),4:N5},
        41:{0:D41+a*(j*d-k),3:D41+d*P+f*k,5:D41+j*d-k},
        49:{0:DA-a*W,4:DA+M,5:DA-W},
        50:{1:DB+(b+k*l)*e+(b*h-l)*I,4:DB-e-hp*I,5:DB+Z},
    }
    growth={
        12:{0:(1-a)*T,1:(1+b+l)*T,4:R,5:U},
        14:{0:(1-a)*T,4:R+g*(1+b+l)*T,5:U},
        28:{0:(1-a)*T,1:(1+b+l)*T-b*R,5:V},
        30:{0:(1-a)*T*Q,5:Q*U+k*N5},
        41:{1:(1+b+l)*D41-l*(D41+j*d-k),2:G,4:F},
        49:{1:DA-b*M+l*W,2:(1-c)*DA,3:H},
        50:{0:J,2:(1-c)*DB,3:K},
    }
    denominators={12:T,14:T,28:T,30:T*Q,41:D41,49:DA,50:DB}
    expressions=dict(P=P,Q=Q,T=T,s=s,hp=hp,D41=D41,DA=DA,DB=DB,I=I,W=W,M=M,R=R,U=U,V=V,
                     F=F,G=G,H=H,Z=Z,J=J,K=K,N2=N2,N5=N5)
    return residents,growth,denominators,expressions


@lru_cache(maxsize=1)
def verify():
    ring=Ring(tuple('abcdefghijkl'));values=[ring.variable(n) for n in ring.names]
    a,b,c,d,e,f,g,h,i,j,k,l=values
    matrix=[[-1,0,0,0,0,a],[0,-1,0,0,-b,-l],[0,0,-1,c,0,0],
            [0,0,-d,-1,0,-f],[0,g,e,0,-1,-h],[-i,0,0,j,k,-1]]
    rates=[-sum(row,ring(0)) for row in matrix]
    residents,growth,denominators,x=algebra(values)
    for support,point in residents.items():
        den=denominators[support];live=tuple(point);det=ring(0)
        if any(v<=0 for v in den.terms.values()):raise ValueError('Nonpositive denominator coefficients')
        for order in permutations(range(len(live))):
            inversions=sum(order[r]>order[s] for r in range(len(order)) for s in range(r+1,len(order)))
            product=ring((-1)**inversions)
            for row,col in enumerate(order):product*= -matrix[live[row]][live[col]]
            det+=product
        if (det-den).terms:raise ValueError('Incorrect determinant '+str(support))
        for row in range(6):
            value=rates[row]*den+sum((matrix[row][col]*pop for col,pop in point.items()),ring(0))
            expected=ring(0) if row in point else growth[support][row]
            if (value-expected).terms:raise ValueError(f'Incorrect face equation {support}:{row}')
    identities={
        '30 resident2 numerator':x['N2']-(x['T']*(x['Q']+l-b*h)-b*e*c*f),
        '49 growth comparison':(b*h-l)*x['W']-b*x['s']*x['DA']-(b*x['M']-l*x['W']),
        'larger Q':1+b*x['s']-x['Q']-b*e,
    }
    for name,value in identities.items():
        if value.terms:raise ValueError('Incorrect identity '+name)
    return dict(determinants=7,face_equations=42,identities=list(identities))


def excludes_root(key,record):
    if not isinstance(key,tuple) or any(type(v) is not int for v in key) or key!=KEY:return False
    if not isinstance(record,(tuple,list)) or len(record)!=3:return False
    scope,high,low=record
    if type(scope) is not int or not 0<=scope<2**64:return False
    if any(not isinstance(flags,(tuple,list)) or len(flags)!=6 for flags in (high,low)):return False
    if any(type(v) is not int or not 0<=v<2**64 for flags in (high,low) for v in flags):return False
    if any(high[row]&low[row] for row in range(6)):return False
    if any(not(scope>>support&1) for support in (30,49)):return False
    if not(low[1]>>49&1):return False
    if any(not(high[row]>>(support^(1<<row))&1) for support in (30,49)
           for row in range(6) if support>>row&1):return False
    verify();return True


if __name__=='__main__':print(json.dumps(verify(),indent=2))
