"""Three exact positive-coefficient certificates for the H50 scalar gap."""
from pathlib import Path
import sys
PUBLIC=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(PUBLIC))
from exact_polynomials import Ring
from distinct_certificate import fraction_substitute,jointly,budget_substitute

def coefficient_certificates():
    ring=Ring(('a','b','d','E','f','g','k','ell','p','u','z','s','w','K','tau','x','y','v'))
    a,b,d,E,f,g,k,ell,p,u,z,s,w,Kvar,tau,x,y,v=[ring.variable(n) for n in ring.names]
    e=1+E;K=k+p;P=1+b*k;VD=1+ell*(e*f+g);T=a*k+ell+p;S0=d*P+e*T
    C3=P+f*S0+g*T;D0=(a-1)*VD+b*d*ell*f-b*K
    Li=d*(1+ell*g)+e*K;Lj=f*(d+e*K)+g*K
    U=(e+b)*C3*VD+g*(e-1)*D0*P
    V=(e+b)*C3*Li+g*(e-1)*D0*S0
    W=(e+b)*C3*Lj-g*(e-1)*D0*P
    R=V+W
    def split_K(poly):
        groups=jointly(poly,('k','p'));degree=max(map(sum,groups),default=0)
        result=sum((coef*Kvar**(pk+pp)*s**pp*(1+s)**(degree-pk-pp)
                    for (pk,pp),coef in groups.items()),ring(0))
        return result,degree
    # d=1/(1+u); z=(1-d)P-eT; p/k=s; K is in the high region.
    high,hd=fraction_substitute(R,'d',ring(1),1+u)
    high,hb=fraction_substitute(high,'b',(1+u)*e*T+(1+u)*z-u,u*k)
    high,hkp=split_K(high)
    high,hK=fraction_substitute(high,'K',1+f+ell*g+(1+f)*w,1+f)
    # g=f*tau+v, d=x/(1+x+y), tau=y/(1+x+y),
    # z=(1-d-tau)P-eT; K>=1, with v=0 at K=1.
    lowge=(R+U*tau).substitute('g',f*tau+v)
    lowge,gd=budget_substitute(lowge,'d','tau',x,y)
    lowge,gb=fraction_substitute(lowge,'b',(1+x+y)*(e*T+z)-1,k)
    lowge,gkp=split_K(lowge)
    lowge,gK=fraction_substitute(lowge,'K',1+f+ell*v,1+f)
    # For K<1 use g=f*tau/(1+v), K=1/(1+w),
    # ell=(1+f)w(1+v)/(f*tau*v*(1+w)), after the same budget.
    lowlt,ld=budget_substitute(R+U*tau,'d','tau',x,y)
    lowlt,lb=fraction_substitute(lowlt,'b',(1+x+y)*(e*T+z)-1,k)
    groups=jointly(lowlt,('g','k','p','ell'))
    G=max(t[0] for t in groups);KP=max(t[1]+t[2] for t in groups);L=max(t[3] for t in groups)
    N=max(t[1]+t[2]+t[3] for t in groups)
    lowlt=ring(0)
    for (pg,pk,pp,pl),coef in groups.items():
        lowlt=lowlt+coef*(f*y)**(pg+L-pl)*s**pp*(1+f)**pl*w**pl*v**(L-pl)*(1+w)**(N-pk-pp-pl)*(1+s)**(KP-pk-pp)*(1+x+y)**(G+pl-pg)*(1+v)**(G+pl-pg)
    return {
      'high':(high,dict(d_degree=hd,b_degree=hb,kp_degree=hkp,K_degree=hK),('s','w')),
      'low_K_ge_one':(lowge,dict(budget_degree=gd,b_degree=gb,kp_degree=gkp,K_degree=gK),('s','v')),
      'low_K_lt_one':(lowlt,dict(budget_degree=ld,b_degree=lb,g_degree=G,kp_degree=KP,ell_degree=L,joint_K_ell_degree=N),('s',))}

def verify_coefficients():
    expected={'high':52610,'low_K_ge_one':86127,'low_K_lt_one':116840}
    result={}
    for name,(poly,recipe,weak) in coefficient_certificates().items():
        if len(poly.terms)!=expected[name] or any(c<=0 for c in poly.terms.values()):
            raise ValueError('Positive-coefficient certificate failed: '+name)
        boundaries={}
        for mask in range(1,1<<len(weak)):
            value=poly;zeroed=[]
            for i,var in enumerate(weak):
                if mask>>i&1:value=value.substitute(var,poly.ring(0));zeroed.append(var)
            if not value.terms or any(c<=0 for c in value.terms.values()):
                raise ValueError('Weak boundary certificate failed: '+name+str(zeroed))
            boundaries[','.join(zeroed)]=dict(terms=len(value.terms),sha256=value.fingerprint())
        result[name]=dict(terms=len(poly.terms),sha256=poly.fingerprint(),recipe=recipe,weak_boundaries=boundaries)
    return dict(status='PASS',positive_coefficient_count=sum(v['terms'] for v in result.values()),certificates=result)
