"""Exact arithmetic behind the two four-support exclusions in FOUR-SUPPORTS.md.

This verifies every equilibrium/growth formula and both positive polynomial
expansions using integer coefficient dictionaries, without a CAS or solver.
The implication from a saturated mixture to the contradictory inequalities
is the written proof. It is not claimed as an end-to-end Lean theorem.
"""
from functools import lru_cache
from itertools import permutations
import json
from exact_polynomials import Ring

KEY=(0x7258a0210,0x125800200)
SUPPORTS=((17,42,44,52),(17,43,44,52))


@lru_cache(maxsize=1)
def verify_four_supports():
    ring=Ring(('a','c','d','e','g','h','j','u','t','q','w','y','z'))
    a,c,d,e,g,h,j,u,t,q,w,y,z=[ring.variable(name) for name in ring.names]
    # These changes of variables follow from saturation, as proved in the note.
    b=1+w;f=1+e+u;i=1+j+t;k=i+q
    D0=1+a*g;E=1+b*e;D1=E+j*f;D2=1+i*d+j*f
    D3=1+i*d+(i*c+k)*h
    N1=(k-i)*E;N2=i*c-j*e+k;N3=(i*c+k)*g+j
    A=(1+d)*D0+c*h;B=d*N1-(1+c)*D1
    C=(f-1-e)*D0;D=(1+e)*D3+f*N3
    E1=(1+a)*D1;E2=(1+a)*D2
    F=a*h*j-D0*(1+i*d)-(i*c+k)*h
    G=(1-g)*D1+h*N1;H=(g-1)*D2-h*N2
    Gprime=D0*D1+h*N1
    J=D0*D2+h*N2;X=D1+b*f*(k-i)

    identities={
        'column cancellation':E1*H+E2*G-(1+a)*h*(i*B+j*e*X),
        'growth numerator':F-(-D0*D3+a*h*N3),
        'added resident comparison':E2*Gprime-E1*H-E2*G-(1+a)*D1*J,
        'positive comparison':J-(D0-h)*D2-h*(D2+N2),
    }
    for name,identity in identities.items():
        if identity.terms: raise ValueError('Failed polynomial identity: '+name)

    matrix=[[-1,0,0,0,-a,0],[0,-1,0,b,0,0],[0,0,-1,0,-c,-d],
            [0,-e,0,-1,0,f],[g,0,0,0,-1,h],[0,0,i,-j,-k,-1]]
    rates=[-sum(row,ring(0)) for row in matrix]
    residents={
        17:{0:D0+a*h,4:D0-h},
        42:{1:D1+b*f*(k-i),3:D1+f*(k-i),5:D1+N1},
        43:{0:(1+a)*D1,1:D1+b*f*(k-i),3:D1+f*(k-i),5:D1+N1},
        44:{2:(1+c)*D2-d*N2,3:(1+e)*D2+f*N2,5:D2+N2},
        52:{2:(1+c*g)*D3-(c*h+d)*N3,4:(1-g)*D3+h*N3,5:D3+N3},
    }
    growth={
        17:{1:(1-b)*D0,2:A,3:-C,5:(1-i+j)*D0+k*h},
        42:{0:E1,2:-B,4:G},43:{2:-B,4:Gprime},
        44:{0:E2,1:E*D2+b*f*N2,4:-H},52:{0:-F,1:(1-b)*D3,3:D},
    }
    denominators={17:D0,42:D1,43:D1,44:D2,52:D3}
    checks=0
    for support,point in residents.items():
        den=denominators[support]
        if any(coefficient<=0 for coefficient in den.terms.values()):
            raise ValueError('Denominator positivity certificate failed')
        live=tuple(point)
        determinant=ring(0)
        for order in permutations(range(len(live))):
            inversions=sum(order[r]>order[s] for r in range(len(order)) for s in range(r+1,len(order)))
            product=ring((-1)**inversions)
            for row,column in enumerate(order):
                product=product*(-matrix[live[row]][live[column]])
            determinant=determinant+product
        if (determinant-den).terms:
            raise ValueError(f'Incorrect principal determinant at {support}')
        for row in range(6):
            actual=rates[row]*den+sum((matrix[row][col]*value for col,value in point.items()),ring(0))
            expected=ring(0) if row in point else growth[support][row]
            if (actual-expected).terms:
                raise ValueError(f'Incorrect resident or growth formula at {support}, {row}')
            checks+=1

    Q=i*D*A-j*C*H
    base=d*E*Q+j*e*b*f*D*A
    grouped=base.by_degree('g');degree_g=max(grouped)
    low=sum((coefficient*(1+y)**(degree_g-degree) for degree,coefficient in grouped.items()),ring(0))
    grouped=base.substitute('g',1+y).by_degree('h');degree_h=max(grouped)
    denominator=q*E;numerator=y*D1+z*denominator
    high=sum((coefficient*numerator**degree*denominator**(degree_h-degree)
              for degree,coefficient in grouped.items()),ring(0))
    expected={
        'low':(3571,'da89d2b7f5cfc28aac048ad6e4cb4847285b8a4b90dbdbd962ee4908147454d2'),
        'high':(16324,'083027e9e6d95ac814f5e660cec36fd1dada819b6be6ad05dc534486df9e2968'),
    }
    report={'resident_and_growth_identities':checks,'principal_determinants':len(residents),
            'other_identities':len(identities),'regions':{}}
    for name,poly in [('low',low),('high',high)]:
        count,digest=expected[name]
        if len(poly.terms)!=count or poly.fingerprint()!=digest:
            raise ValueError('Independent coefficient fingerprint differs: '+name)
        if any(coefficient<=0 for coefficient in poly.terms.values()):
            raise ValueError('Nonpositive polynomial coefficient: '+name)
        yindex=ring.names.index('y')
        boundary=[(m,c) for m,c in sorted(poly.terms.items()) if m[yindex]==0]
        if not boundary: raise ValueError('Missing strict monomial at g=1')
        report['regions'][name]={'terms':count,'sha256':digest,'strict_boundary_monomial':boundary[0]}
    return report


def excludes(key,active):
    if key!=KEY or tuple(active) not in SUPPORTS:
        return False
    verify_four_supports()
    return True


if __name__=='__main__':
    print(json.dumps(verify_four_supports(),indent=2))
