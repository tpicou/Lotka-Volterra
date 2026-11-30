"""Exact compensated-slope identities and positive endpoint certificate.

Only standard-library sparse integer arithmetic is used. The inequality
implications and applicability guards are written separately in PROOF.md.
"""
from functools import lru_cache
from pathlib import Path
import hashlib,json,sys
HERE=Path(__file__).resolve().parent;ROOT=HERE
sys.path.insert(0,str(ROOT))
from exact_polynomials import Ring


def algebra(v):
    a,c,d,e,f,g,h,i,j,q,E,l,r=v
    k=i+q;D0=1+a*g;V=1+i*d;U=i*c+k;D1=E+j*f;D2=V+j*f;D3=V+U*h
    delta=d*q-1-c;rho=h*q+1-g;T=d*k-c
    A=(1+d)*D0+c*h;B=delta*E-(1+c)*j*f;C=(f-1-e)*D0
    D=(1+e)*D3+f*(U*g+j);WE=q*D2-(U-j*e);W=WE*E-j*f*(U-j*e)
    V2=e*V+f*U;G=rho*E-(g-1)*j*f;H=(g-1)*D2-h*(U-j*e)
    Z=V-j*d-g*T+h*(U-c*j);R44=(1+c)*D2-d*(U-j*e)
    Y=f*q*H+V2*G
    F=a*h*j-D0*V-U*h;Fp=F+l*D3
    E1=(1+a)*D1;E2=(1+a)*D2
    P0=D*A*(E1*H+E2*G)-F*C*B*H
    linear=D*c*g*(1+a)*h*W+D*A*Y-D3*C*B*H
    quadratic=D*c*g*Y
    gap=D*(A+c*g*l)*((E1+l*f*q)*H+(E2+l*V2)*G)-Fp*C*B*H
    N=rho*(D*A+j*d*D3*C)+j*h*(D*c*g*(1+a)-D3*C*delta)
    LE=D*c*g*(1+a)*h*WE+D*A*V2*rho-D3*C*delta*H
    S=D*(c*h*WE+(1+d)*V2*rho)-D3*(f-1-e)*delta*H
    Dr=(1+e)*D3+f*(U*(1+h*q-r)+j)
    Hr=h*WE-r*D2
    Sr=Dr*(c*h*WE+(1+d)*V2*r)-D3*(f-1-e)*delta*Hr
    Ar=delta*(1+h*k)+j*(d+h*c)
    return locals()


@lru_cache(maxsize=1)
def verify():
    names=('a','c','d','e','f','g','h','i','j','q','E','l','r','u','t','delta')
    ring=Ring(names);v=[ring.variable(name) for name in names]
    a,c,d,e,f,g,h,i,j,q,E,l,r,u,t,delta=v
    x=algebra(v[:13]);checked=[]
    def identity(name,value):
        if value.terms:raise ValueError('Incorrect identity: '+name)
        checked.append(name)
    identity('quadratic added-edge gap',x['gap']-x['P0']-l*x['linear']-l*l*x['quadratic'])
    identity('affine E slope',x['linear'].by_degree('E').get(1,ring(0))-x['LE'])
    identity('compensated slope',x['LE']-x['D0']*x['S']-x['D']*c*h*((g-1)*x['WE']+x['V2']*x['rho']))
    identity('rho parameterization',x['Sr'].substitute('r',x['rho'])-x['S'])
    identity('rho quadratic coefficient',x['Sr'].by_degree('r').get(2,ring(0))+f*x['U']*(1+d)*x['V2'])
    if max(x['Sr'].by_degree('r'))!=2:raise ValueError('Wrong rho degree')
    identity('resident52 rho relation',x['T']*x['rho']-x['Ar']-x['Z'])
    identity('positive T expression',x['T']-x['V']-x['delta'])
    identity('positive WE expression',x['WE']-i*x['delta']-j*(f*q+e))
    identity('G=1 H comparison',x['H'].substitute('g',ring(1))-h*j*e+h*x['U'])
    identity('H rho representation',x['H']-h*x['WE']+x['rho']*x['D2'])
    identity('G parameterization',x['G']-x['rho']*E+(g-1)*j*f)
    groups=x['linear'].by_degree('E')
    if max(groups)!=1:raise ValueError('Wrong E degree')
    identity('positive affine E boundary',groups.get(0,ring(0))*x['rho']+
             groups.get(1,ring(0))*(g-1)*j*f-f*q*x['H']*x['N'])
    positiveN=(x['Z']*(x['D']*x['A']+j*d*x['D3']*x['C'])+
       x['delta']*(1+h*x['k'])*x['D']*x['A']+j*(d+h*c)*x['D']*x['A']+
       j*x['D3']*x['C']*x['delta']*(d+h*c)+j*j*d*x['D3']*x['C']*(d+h*c)+
       j*h*x['T']*x['D']*c*g*(1+a))
    identity('positive affine boundary remainder',x['T']*x['N']-positiveN)
    # Clear T^2 in S evaluated at r=Ar/T, with no rational arithmetic.
    rho_terms=x['Sr'].by_degree('r')
    endpoint=sum((coefficient*x['Ar']**power*x['T']**(2-power)
                  for power,coefficient in rho_terms.items()),ring(0))
    # Positive coordinates: f=1+e+u, i=1+j+t, q=(1+c+delta)/d.
    endpoint=endpoint.substitute('f',1+e+u).substitute('i',1+j+t)
    by_q=endpoint.by_degree('q');degree=max(by_q)
    if degree>6:raise ValueError('Unexpected q denominator power')
    positive=sum((coefficient*(1+c+delta)**power*d**(degree-power)
                  for power,coefficient in by_q.items()),ring(0))
    # Cancel only an explicitly common positive power of d to use the
    # independent SymPy audit's smaller clearing factor d^4.
    if degree>4:
        index=names.index('d');power=degree-4
        if any(m[index]<power for m in positive.terms):raise ValueError('Cannot clear with d^4')
        from exact_polynomials import Poly
        positive=Poly(ring,{tuple(n-power if pos==index else n for pos,n in enumerate(m)):value
                            for m,value in positive.terms.items()})
    if len(positive.terms)!=8752 or any(value<=0 for value in positive.terms.values()):
        raise ValueError('Endpoint coefficient positivity failed')
    compact_names=('c','d','e','h','j','u','t','delta')
    indices=[names.index(name) for name in compact_names]
    compact=sorted((tuple(m[index] for index in indices),coefficient) for m,coefficient in positive.terms.items())
    if len({m for m,_ in compact})!=len(compact):raise ValueError('Unexpected remaining variables')
    fingerprint=hashlib.sha256(json.dumps(compact,separators=(',',':')).encode()).hexdigest()
    return dict(identities=checked,identity_count=len(checked),endpoint_variables=compact_names,
                endpoint_terms=len(compact),all_endpoint_coefficients_positive=True,
                endpoint_coefficient_sha256=fingerprint,clearing_factor='(d*k-c)^2*d^4',
                positive_substitutions='f=1+e+u,i=1+j+t,q=(1+c+delta)/d',
                scope='Guarded G>0 four-support exclusion; see complete written inequalities and separate root coverage')


if __name__=='__main__':
    result=verify();(HERE/'exact-certificate.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result),flush=True)
