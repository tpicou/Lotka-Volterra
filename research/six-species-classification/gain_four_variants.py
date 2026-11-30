"""Exact nested21 and replacement43 identities, with independently audited proof."""
from functools import lru_cache
import hashlib,json
from gain_four_certificate import Ring,algebra


@lru_cache(maxsize=1)
def verify():
    names=('a','c','d','e','f','g','h','i','j','q','E','l','r','u','t','delta')
    ring=Ring(names);v=[ring.variable(name) for name in names]
    a,c,d,e,f,g,h,i,j,q,E,l,r,u,t,delta=v;x=algebra(v[:13]);checked=[]
    def identity(name,value):
        if value.terms:raise ValueError('Incorrect identity '+name)
        checked.append(name)
    J0=x['D0']*x['D2']+h*(x['U']-j*e)
    Gp=x['D0']*x['D1']+h*q*E
    identity('positive J0 resident decomposition',J0-(x['D0']-h)*x['D2']-h*(x['D2']+x['U']-j*e))
    identity('43 growth',Gp-x['G']-g*x['E1'])
    omega=1+i*d+j;Ai=omega*x['D0']+x['U']*h
    certificates=[]
    for label,A0,alpha,scale,omega0 in [('ordinary',x['A'],c,ring(1),1+d),('effective21',Ai,x['U'],i,omega)]:
        linear=x['D']*alpha*g*(1+a)*h*x['W']+x['D']*A0*x['Y']-scale*x['D3']*x['C']*x['B']*x['H']
        LE=x['D']*alpha*g*(1+a)*h*x['WE']+x['D']*A0*x['V2']*x['rho']-scale*x['D3']*x['C']*x['delta']*x['H']
        S=x['D']*(alpha*h*x['WE']+omega0*x['V2']*x['rho'])-scale*x['D3']*(f-1-e)*x['delta']*x['H']
        identity(label+' affine E slope',linear.by_degree('E').get(1,ring(0))-LE)
        identity(label+' compensation',LE-x['D0']*S-x['D']*alpha*h*((g-1)*x['WE']+x['V2']*x['rho']))
        N=x['rho']*(x['D']*A0+j*d*scale*x['D3']*x['C'])+j*h*(x['D']*alpha*g*(1+a)-scale*x['D3']*x['C']*x['delta'])
        groups=linear.by_degree('E')
        identity(label+' G-boundary',groups.get(0,ring(0))*x['rho']+groups.get(1,ring(0))*(g-1)*j*f-f*q*x['H']*N)
        positiveN=(x['Z']*(x['D']*A0+j*d*scale*x['D3']*x['C'])+
            x['delta']*(1+h*x['k'])*x['D']*A0+j*(d+h*c)*x['D']*A0+
            j*scale*x['D3']*x['C']*x['delta']*(d+h*c)+j*j*d*scale*x['D3']*x['C']*(d+h*c)+
            j*h*x['T']*x['D']*alpha*g*(1+a))
        identity(label+' positive boundary',x['T']*N-positiveN)
        Sr=x['Dr']*(alpha*h*x['WE']+omega0*x['V2']*r)-scale*x['D3']*(f-1-e)*x['delta']*x['Hr']
        identity(label+' rho realization',Sr.substitute('r',x['rho'])-S)
        identity(label+' concavity coefficient',Sr.by_degree('r').get(2,ring(0))+f*x['U']*omega0*x['V2'])
        P43=x['D']*(A0+alpha*g*l)*(x['E2']+l*x['V2'])*(Gp+g*l*f*q)-scale*x['Fp']*x['C']*x['B']*x['H']
        L43=x['D']*alpha*g*x['E2']*Gp+x['D']*A0*(x['V2']*Gp+x['E2']*g*f*q)-scale*x['D3']*x['C']*x['B']*x['H']
        LE43=x['D']*alpha*g*x['E2']*(x['D0']+h*q)+x['D']*A0*x['V2']*(x['D0']+h*q)-scale*x['D3']*x['C']*x['delta']*x['H']
        identity(label+' 43 linear coefficient',P43.by_degree('l').get(1,ring(0))-L43)
        identity(label+' 43 E slope',L43.by_degree('E').get(1,ring(0))-LE43)
        identity(label+' 43 slope improvement',LE43-LE-x['D']*alpha*g*(1+a)*J0-x['D']*A0*x['V2']*g*(1+a))
        identity(label+' 43 quadratic coefficient',P43.by_degree('l').get(2,ring(0))-
                 (x['D']*alpha*g*(x['V2']*Gp+x['E2']*g*f*q)+x['D']*A0*x['V2']*g*f*q))
        identity(label+' 43 cubic coefficient',P43.by_degree('l').get(3,ring(0))-x['D']*alpha*g*x['V2']*g*f*q)
        # At E_b=(1+c)jf/delta, B=0, so the negative term vanishes.
        groups=L43.by_degree('E')
        Gpb=x['D0']*((1+c)*j*f+j*f*x['delta'])+h*q*(1+c)*j*f
        positiveLb=x['D']*alpha*g*x['E2']*Gpb+x['D']*A0*(x['V2']*Gpb+x['E2']*g*f*q*x['delta'])
        identity(label+' 43 positive B-boundary',groups.get(0,ring(0))*x['delta']+
                 groups.get(1,ring(0))*(1+c)*j*f-positiveLb)
        if label=='effective21':
            endpoint=sum((coefficient*x['Ar']**power*x['T']**(2-power)
                          for power,coefficient in Sr.by_degree('r').items()),ring(0))
            endpoint=endpoint.substitute('f',1+e+u).substitute('i',1+j+t)
            groups=endpoint.by_degree('q');degree=max(groups)
            positive=sum((coefficient*(1+c+delta)**power*d**(degree-power)
                          for power,coefficient in groups.items()),ring(0))
            compact_names=('c','d','e','h','j','u','t','delta');indices=[names.index(n) for n in compact_names]
            compact=sorted((tuple(m[idx] for idx in indices),coef) for m,coef in positive.terms.items())
            negative=sum(value<0 for _,value in compact)
            if len(compact)!=13771 or any(value<=0 for _,value in compact):
                raise ValueError('Effective endpoint coefficient positivity failed')
            fingerprint=hashlib.sha256(json.dumps(compact,separators=(',',':')).encode()).hexdigest()
            if fingerprint!='120050c097971143576fc29ce1d89b20d6ffe7e09a31b9caf0606478798f1e76':
                raise ValueError('Effective endpoint coefficient dictionary changed')
            certificates.append(dict(label=label,terms=len(compact),negative=negative,clearing_d_power=degree,
                variables=compact_names,sha256=fingerprint))
    return dict(identities=checked,identity_count=len(checked),endpoint_certificates=certificates)


if __name__=='__main__':
    from pathlib import Path
    result=verify();(Path(__file__).resolve().parent/'variant-certificate.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result))
