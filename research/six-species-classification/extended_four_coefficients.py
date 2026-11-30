"""Exact positive coefficients after combining supports17 and21."""
from functools import lru_cache
from pathlib import Path
import sys
import json
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from exact_polynomials import Ring

@lru_cache(maxsize=1)
def verify():
    ring=Ring(('a','c','d','e','g','h','j','u','t','q','w','y','z'))
    a,c,d,e,g,h,j,u,t,q,w,y,z=[ring.variable(name) for name in ring.names]
    b=1+w;f=1+e+u;i=1+j+t;k=i+q
    D0=1+a*g;E=1+b*e;D1=E+j*f;D2=1+i*d+j*f;D3=1+i*d+(i*c+k)*h
    N2=i*c-j*e+k;N3=(i*c+k)*g+j
    Abar=(1+i*d+j)*D0+(i*c+k)*h
    C=(f-1-e)*D0;D=(1+e)*D3+f*N3;H=(g-1)*D2-h*N2
    base=i*d*E*(D*Abar-j*C*H)+j*e*b*f*D*Abar
    grouped=base.by_degree('g');degree=max(grouped)
    low=sum((coef*(1+y)**(degree-power) for power,coef in grouped.items()),ring(0))
    grouped=base.substitute('g',1+y).by_degree('h');degree=max(grouped)
    den=q*E;num=y*D1+z*den
    high=sum((coef*num**power*den**(degree-power) for power,coef in grouped.items()),ring(0))
    result={name:dict(terms=len(poly.terms),negative=sum(v<0 for v in poly.terms.values()),
                      sha256=poly.fingerprint()) for name,poly in [('low',low),('high',high)]}
    expected={'low':(7148,'f441bcc13876958ed1e1e89ee75f5b4ce41bb512bfec7deaac08ae56dccca0e1'),
              'high':(32656,'bad5f4e7deecbf40f37d65080a2f33b492e2df64c02287bb5cf370ec2ed4672a')}
    for name,poly in [('low',low),('high',high)]:
        if (len(poly.terms),poly.fingerprint())!=expected[name]:raise ValueError('Coefficient dictionary differs')
        if not poly.terms or any(v<=0 for v in poly.terms.values()):raise ValueError('Nonpositive coefficient')
        boundary=[(m,c) for m,c in sorted(poly.terms.items()) if m[ring.names.index('y')]==0]
        if not boundary:raise ValueError('No strict boundary monomial')
        result[name]['strict_boundary_monomial']=boundary[0]
    return result


def main():
    result=verify()
    print(json.dumps(result,indent=2))

if __name__=='__main__':main()
