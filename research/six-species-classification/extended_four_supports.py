"""Exact four- and five-support exclusions after adding positive growth 1<-6.

This analytic lemma is used with the complete extended-mixture root replay.
"""
from functools import lru_cache
from itertools import permutations
import json,sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
RESEARCH=HERE
sys.path.insert(0,str(RESEARCH))
from exact_polynomials import Ring
from four_supports import verify_four_supports
from extended_four_coefficients import verify as verify_five_coefficients

KEY=(0x7a6850808,0xa6800008)
PATTERN='-00+00/0-00--/00-0-+/-00-0+/00+0-+/0+0---'
PERMUTATION=(2,0,1,3,4,5)
SUPPORTS=((20,41,42,50),(20,42,45,50),
          (20,22,41,42,50),(20,22,42,45,50))


@lru_cache(maxsize=1)
def verify():
    old=verify_four_supports()
    base='-000-+/0-0+00/00-0--/0-0-0+/+000-+/00+---'.split('/')
    permuted=[['0']*6 for _ in range(6)]
    for row in range(6):
        for col in range(6):permuted[PERMUTATION[row]][PERMUTATION[col]]=base[row][col]
    if '/'.join(map(''.join,permuted))!=PATTERN:raise ValueError('Incorrect pattern permutation')
    ring=Ring(tuple('abcdefghijkl'))
    a,b,c,d,e,f,g,h,i,j,k,l=[ring.variable(name) for name in ring.names]
    D0=1+a*g;E=1+b*e;D1=E+j*f;D2=1+i*d+j*f;D3=1+i*d+(i*c+k)*h
    N1=(k-i)*E;N2=i*c-j*e+k;N3=(i*c+k)*g+j
    A=(1+d)*D0+c*h;Ap=A+c*g*l;B=d*N1-(1+c)*D1
    C=(f-1-e)*D0;D=(1+e)*D3+f*N3
    E1=(1+a)*D1;E2=(1+a)*D2;E1p=E1+l*N1;E2p=E2+l*N2
    F=a*h*j-D0*(1+i*d)-(i*c+k)*h;Fp=F-l*N3
    G=(1-g)*D1+h*N1;H=(g-1)*D2-h*N2
    Gp=G+g*E1p;X=D1+b*f*(k-i)
    Z=(1+a)*h+l*(g-1);W=i*B+j*e*X
    Jp=D0*D2+(h+g*l)*N2
    Abar=(1+i*d+j)*D0+(i*c+k)*(h+g*l)
    L=(1-i+j)*D0+k*(h+g*l)
    identities={
        'combined growth':E1p*H+E2p*G-Z*W,
        'strict ratio comparison':j*Z-Fp-(j*h+D0*(1+i*d)+(i*c+k)*h+l*g*(i*c+k+j)),
        'added resident comparison':E2p*Gp-(E1p*H+E2p*G)-E1p*Jp,
        'positive J':Jp-(D0-h-g*l)*D2-(h+g*l)*(D2+N2),
        'positive added growth':Gp-D0*D1-(h+g*l)*N1,
        'combined17and21':L+i*Ap-Abar,
    }
    for name,value in identities.items():
        if value.terms:raise ValueError('Failed identity: '+name)
    matrix=[[-1,0,0,0,-a,l],[0,-1,0,b,0,0],[0,0,-1,0,-c,-d],
            [0,-e,0,-1,0,f],[g,0,0,0,-1,h],[0,0,i,-j,-k,-1]]
    rates=[-sum(row,ring(0)) for row in matrix]
    residents={
        17:{0:D0+a*h-l,4:D0-h-g*l},
        21:{0:D0+a*h-l,2:Ap,4:D0-h-g*l},
        42:{1:D1+b*f*(k-i),3:D1+f*(k-i),5:D1+N1},
        43:{0:E1p,1:D1+b*f*(k-i),3:D1+f*(k-i),5:D1+N1},
        44:{2:(1+c)*D2-d*N2,3:(1+e)*D2+f*N2,5:D2+N2},
        52:{2:(1+c*g)*D3-(c*h+d)*N3,4:(1-g)*D3+h*N3,5:D3+N3},
    }
    growth={17:{1:(1-b)*D0,2:Ap,3:-C,5:(1-i+j)*D0+k*(h+g*l)},
            21:{1:(1-b)*D0,3:-C,5:Abar},
            42:{0:E1p,2:-B,4:G},43:{2:-B,4:Gp},
            44:{0:E2p,1:E*D2+b*f*N2,4:-H},52:{0:-Fp,1:(1-b)*D3,3:D}}
    denominators={17:D0,21:D0,42:D1,43:D1,44:D2,52:D3}
    for support,point in residents.items():
        den=denominators[support];live=tuple(point)
        if any(value<=0 for value in den.terms.values()):raise ValueError('Nonpositive determinant coefficients')
        determinant=ring(0)
        for order in permutations(range(len(live))):
            inversions=sum(order[r]>order[s] for r in range(len(order)) for s in range(r+1,len(order)))
            product=ring((-1)**inversions)
            for row,column in enumerate(order):product=product*(-matrix[live[row]][live[column]])
            determinant=determinant+product
        if (determinant-den).terms:raise ValueError('Incorrect determinant')
        for row in range(6):
            actual=rates[row]*den+sum((matrix[row][col]*value for col,value in point.items()),ring(0))
            expected=ring(0) if row in point else growth[support][row]
            if (actual-expected).terms:raise ValueError(f'Incorrect face formula {support}:{row}')
    return {'determinants':6,'face_equations':36,'new_identities':list(identities),
            'reused_positive_polynomial_certificate':old['regions'],
            'five_support_positive_polynomials':verify_five_coefficients()}


def excludes(key,active,record):
    if not isinstance(key,tuple) or len(key)!=2 or any(type(v) is not int for v in key):return False
    if not isinstance(active,(tuple,list)) or any(type(s) is not int for s in active):return False
    if key!=KEY or tuple(active) not in SUPPORTS:return False
    if not isinstance(record,(tuple,list)) or len(record)!=3:return False
    scope,high,low=record
    if type(scope) is not int or not 0<=scope<2**64:return False
    if any(not isinstance(flags,(tuple,list)) or len(flags)!=6 for flags in (high,low)):return False
    if any(type(v) is not int or not 0<=v<2**64 for flags in (high,low) for v in flags):return False
    if any(high[row]&low[row] for row in range(6)):return False
    if any(not(scope>>s&1) for s in active):return False
    if any(not(high[row]>>(s^(1<<row))&1) for s in active for row in range(6) if s>>row&1):return False
    if 41 in active and not(high[2]>>42&1):return False
    verify()
    return True


if __name__=='__main__':print(json.dumps(verify(),indent=2))
