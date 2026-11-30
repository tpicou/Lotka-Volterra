"""Independent exact resident and growth equations for old1<-4 gain."""
from functools import lru_cache
from itertools import permutations
from pathlib import Path
import json,sys
ROOT=Path(__file__).resolve().parent;sys.path.insert(0,str(ROOT))
from exact_polynomials import Ring
KEY=(0x6a5988810,0xa0980010);PERMUTATION=(2,0,1,4,3,5)


@lru_cache(maxsize=1)
def verify_faces():
    ring=Ring(tuple('abcdefghijkl'));a,b,c,d,e,f,g,h,i,j,k,l=[ring.variable(n) for n in ring.names]
    D0=1+a*g;E=1+b*e;D1=E+j*f;D2=1+i*d+j*f;U=i*c+k;D3=1+i*d+U*h
    q=k-i;N1=q*E;N2=U-j*e;N3=U*g+j
    A=(1+d)*D0+c*h;Ap=A+c*g*l;B=d*N1-(1+c)*D1;C=(f-1-e)*D0;D=(1+e)*D3+f*N3
    V2=e*(1+i*d)+f*U;E1=(1+a)*D1;E1p=E1+l*f*q;E2=(1+a)*D2;E2p=E2+l*V2
    F=a*h*j-D0*(1+i*d)-U*h;Fp=F+l*D3;G=(1-g)*D1+h*N1;H=(g-1)*D2-h*N2
    L=(1-i+j)*D0+k*(h+g*l);barA=(1+i*d+j)*D0+U*(h+g*l)
    faces={17:({0:D0+a*h-l,4:D0-h-g*l},D0),
           21:({0:D0+a*h-l,2:Ap,4:D0-h-g*l},D0),
           42:({1:D1+b*f*q,3:D1+f*q,5:D1+N1},D1),
           43:({0:E1p,1:D1+b*f*q,3:D1+f*q,5:D1+N1},D1),
           44:({2:(1+c)*D2-d*N2,3:(1+e)*D2+f*N2,5:D2+N2},D2),
           52:({2:(1+c*g)*D3-(c*h+d)*N3,4:(1-g)*D3+h*N3,5:D3+N3},D3)}
    growth={17:{1:(1-b)*D0,2:Ap,3:-C,5:L},21:{1:(1-b)*D0,3:-C,5:barA},
            42:{0:E1p,2:-B,4:G},43:{2:-B,4:G+g*E1p},
            44:{0:E2p,1:D2+b*V2,4:-H},52:{0:-Fp,1:(1-b)*D3,3:D}}
    matrix=[[-1,0,0,l,-a,0],[0,-1,0,b,0,0],[0,0,-1,0,-c,-d],
            [0,-e,0,-1,0,f],[g,0,0,0,-1,h],[0,0,i,-j,-k,-1]]
    rates=[-sum(row,ring(0)) for row in matrix];checked=[]
    def identity(label,value):
        if value.terms:raise ValueError('Incorrect identity '+label)
        checked.append(label)
    for support,(point,den) in faces.items():
        if any(value<=0 for value in den.terms.values()):raise ValueError('Nonpositive determinant coefficients')
        live=tuple(point);det=ring(0)
        for order in permutations(range(len(live))):
            sign=(-1)**sum(order[x]>order[y] for x in range(len(order)) for y in range(x+1,len(order)))
            term=ring(sign)
            for row,col in enumerate(order):term*= -matrix[live[row]][live[col]]
            det+=term
        identity('determinant'+str(support),det-den)
        for row in range(6):
            actual=rates[row]*den+sum((matrix[row][col]*value for col,value in point.items()),ring(0))
            identity(f'face{support}:row{row}',actual-growth[support].get(row,ring(0)))
    identity('effective21 gain',L+i*Ap-barA)
    return dict(determinants=len(faces),face_equations=6*len(faces),other_identities=1,identities=checked)


if __name__=='__main__':print(json.dumps(verify_faces()))
