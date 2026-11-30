"""H14 coupled-source theorem with positive A[3,1], zero c,m, and t>0."""
from functools import lru_cache

from coupled_t import F41, F57
from downward_gate import bind_profile, physical_selection, relabel
from exact_polynomials import Ring

PROFILES = {
    (0x66C198328, 0x64C008200): "oj",
    (0x74A528630, 0x740408400): "nj",
    (0x56C198328, 0x54C008200): "no",
    (0x76C198328, 0x74C008200): "noj",
    (0x709C22518, 0x600422010): "o",
    (0x54C4B0628, 0x548010200): "n",
}
KEYS = frozenset(PROFILES)


@lru_cache(None)
def bindings():
    result = {}
    for key, optional in PROFILES.items():
        rows = ("-0000-", "0-00+0", "00-+0-", "0+--+" + ("-" if "n" in optional else "0"),
                "+-" + ("-" if "o" in optional else "0") + "--" + ("-" if "j" in optional else "0"),
                "+0+00-")
        result[key] = bind_profile(key, rows)
    return result


def eligible(key, active, record):
    ds = physical_selection(key, active, record, bindings())
    if ds in F57:
        return True
    if ds not in F41:
        return False
    p = bindings()[key]
    return bool(record[1][p[2]] & (1 << relabel(41, p)))


@lru_cache(None)
def verify():
    labels = []
    def eq(label, lhs, rhs):
        if (lhs - rhs).terms or label in labels:
            raise ValueError(label)
        labels.append(label)

    ring = Ring(tuple("abdefghijkpnotw"))
    a,b,d,e,f,g,h,i,j,k,p,n,o,t,w = map(ring.variable, ring.names)
    P, Q, Tm = 1+a*k, 1+b*h, 1+i*g
    l = P*p
    F, jb, gh = f+n*p, j+a*t, g+b*w
    mat = [[-1,0,0,0,0,-a], [0,-1,0,0,b,0], [0,0,-1,d,0,-e],
           [0,w,-f,-1,g,-n], [t,-h,-o,-i,-1,-j], [k,0,l,0,0,-1]]
    M = [[-ring(z) for z in row] for row in mat]
    rates = [sum(row,ring(0)) for row in M]

    @lru_cache(None)
    def det(rows,cols):
        if not rows:
            return ring(1)
        r = rows[0]
        return sum(((-1)**aidx * (rates[r] if cidx==6 else M[r][cidx]) *
                    det(rows[1:],cols[:aidx]+cols[aidx+1:]) for aidx,cidx in enumerate(cols)),ring(0))

    def face(s):
        rows = tuple(i for i in range(6) if s & (1<<i))
        den=det(rows,rows)
        x=[ring(0) for _ in range(6)]
        for idx,r in enumerate(rows):
            x[r]=det(rows,rows[:idx]+(6,)+rows[idx+1:])
        growth=[rhs*den-sum((z*v for z,v in zip(row,x)),ring(0)) for row,rhs in zip(M,rates)]
        return den,x,growth

    def strict_coeff(label, poly):
        opt = [ring.names.index(v) for v in 'noj']
        if not poly.terms or min(poly.terms.values())<=0 or not any(all(m[i]==0 for i in opt) for m in poly.terms):
            raise ValueError(label)
        labels.append(label)

    faces={s:face(s) for s in (22,23,41,45,51,54,57,60)}
    for s,(den,x,v) in faces.items():
        strict_coeff(f'determinant {s}',den)
        for r in range(6):
            if s & (1<<r):
                eq(f'resident {s}/{r}',v[r],ring(0))
                eq(f'border {s}/{r}',x[r],face(s^(1<<r))[2][r])
    E, D = d-1-e*p, 1+d*F+e*p
    U, C, A0 = D-d*(g+w), b-1, i*F-jb*p-o
    L = i*(F-g-w)-1-h-jb*p-o
    HN = D*(1+h+i*(g+w))-d*(g+w)*A0
    GQ = Q*(1+F)+gh*(i+jb*p+o)
    strict_coeff('positive G', GQ)
    strict_coeff('positive H', HN)
    for s,(den,x,gr) in faces.items():
        if s in (22,23,54):
            q,sn = den-x[5],x[2]-den
            J=q+p*sn
            eq(f'source displacement {s}',sn,e*q-d*den)
            eq(f'source row3 {s}',Q*(-gr[3]),(F*sn-den-n*J)*Q-gh*(i*den+j*q-o*sn-t*den)
               -(gh*t*(1+a)*den if s==23 else ring(0)))
            eq(f'source combined row {s}', gr[5]+k*gr[0],P*J)
            if s==54:
                eq('source54 q', (1+e*l)*q,(k+l*d)*den)
                eq('source54 row5',q,k*den-l*sn)
            if s in (22,54):
                eq(f'source row0 {s}',gr[0],den+a*q)
            if s==22:
                eq('source22 row5',gr[5],(1-k)*den+l*sn)
            if s==23:
                eq('source23 row5',gr[5],P*(den+p*sn))
        if s==51:
            eq('51 x5',x[5],(1-p)*den)
            eq('51 row2',gr[2],-E*den)
            eq('51 row3',Q*gr[3],GQ*den)
        if s==41:
            eq('41 row1',gr[1],-C*den)
            eq('41 row2',gr[2],U*den)
            eq('41 row4',gr[4],-L*den)
        if s==45:
            eq('45 row1',gr[1],-C*den)
            eq('45 row4',D*gr[4],HN*den)
        if s==57:
            eq('57 x4',Tm*x[4],-L*den)
            eq('57 row1',gr[1],-C*den+b*x[4])
            eq('57 row2',gr[2],U*den+d*g*x[4])
        if s==60:
            u,y,v,z = (x[r]-den for r in (2,3,4,5))
            eq('60 loss0',-gr[0],a*z-den)
            eq('60 gain1',gr[1],den+b*v)
            eq('60 row5',l*u,k*den+z)
            eq('60 row2',d*y,u+e*z)
            eq('60 row3',g*v,y+F*u+n*(z-p*u)+w*den)
            eq('60 row4',h*den,v+o*u+i*y+j*z+t*den)
            eq('60 combined row',k*(-gr[0]),P*(z-p*u))

    ring = Ring(('a','b','d','e','F','g','i','j','p','q','s','u','v','y','z','n','o','t','v0','w'))
    a,b,d,e,F,g,i,j,p,q,s,u,v,y,z,n,o,t,v0,w = map(ring.variable, ring.names)
    h0=v+o*u+i*y+j*z
    h=h0+t
    Q0,Q=1+b*h0,1+b*h
    gh,jb=g+b*w,j+a*t
    E,D=d-1-e*p,1+d*F+e*p
    L=i*(F-g-w)-1-h-jb*p-o
    Z,J=z-p*u,q+p*s
    U=D-d*(g+w)
    delta=F-g-w+g*v0-y
    middle=(1+i*g)*v0+L
    terminal=g*v-y-F*u-n*Z-w
    eq('57 terminal compensation',(1+i*g)*delta-((F+g*o)*(1+u)+n*Z+g*j*(z+p)+g*t*(1+a*p)),g*middle+terminal)
    eq('strict middle row2',U+d*g*v0-d*y,1+e*p+d*delta)
    A0=i*F-jb*p-o
    HN=D*(1+h+i*(g+w))-d*(g+w)*A0
    eq('45 endpoint compensation',HN-A0*d*y,
       D*(1+v)+i*(1+e*p)*(y+g+w)+j*(D*z+d*p*(g+w+y))+
       o*(D*u+d*(g+w+y))+t*(D+a*d*p*(g+w+y)))
    eq('45 endpoint ratio',HN+D*L,A0*U)
    eq('41 terminal comparison',i*(F-g-w-y),1+v+o*(1+u)+j*(z+p)+t*(1+a*p)+L)
    eq('terminal population order', g*(v-(1-v0)*u)-w,y+n*Z+u*(F-g+g*v0)+terminal)
    eq('physical source comparison',d*y*J-Z*E-u*(J+p*E)-z*(1+s)*(1+e*p),
       J*(d*y-u-e*z)+z*(e*q-d-s))
    Ceff=b*(1-v0)-1
    R=1+b*v
    A=R-Ceff*s
    eq('source bracket',A,1+s+b*(v-(1-v0)*s))
    GQ=Q*(1+F)+gh*(i+jb*p+o)
    WQ=(F*s-1-n*J)*Q-gh*(i+q*j-o*s-t)
    base=Q0*(F*A+R+Ceff)+gh*i*(R+Ceff)+gh*j*(p*R+q*Ceff)+gh*o*A+Ceff*n*J*Q0
    slope=(b*F*A-gh*Ceff)+b*(R+Ceff)+b*Ceff*n*J+gh*p*R*a
    eq('positive gA margin for negative s',g*A-gh,b*(g*v-w)-g*Ceff*s)
    eq('positive gA margin for nonnegative s',g*A-gh,
       g*s+b*(g*(v-(1-v0)*u)-w+g*(1-v0)*(u-s)))
    eq('positive middle coefficient',b*F-g*Ceff,b*(F-g*(1-v0))+g)
    eq('slope margin',g*(b*F*A-gh*Ceff),b*F*(g*A-gh)+gh*(b*F-g*Ceff))
    eq('source loss comparison',R*GQ-Ceff*WQ,base+t*slope)
    return {'status':'PASS','exact_checks':len(labels),'labels':labels}


def excludes(key,active,record):
    if not eligible(key,active,record):
        return False
    verify()
    return True
