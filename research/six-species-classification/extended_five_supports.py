"""Exact extension of FIVE-SUPPORTS.md, adding inhibitory species 6 to species 2.

The elementary inequalities are proved in the note. This replay uses only
integer polynomial dictionaries; it needs neither a CAS nor an SMT solver.
The complete analytic argument is not claimed as an end-to-end Lean theorem.
"""
from functools import lru_cache
from itertools import permutations
import json
from exact_polynomials import Ring

KEY = (0x76c890220, 0x704000220)
PATTERN = '-0000+/0-0+00/00-0--/0-0-+-/00+0--/-00++-'
SUPPORTS = ((12, 28, 41, 49, 50), (14, 28, 41, 49, 50),
            (12, 14, 28, 41, 49, 50))
# Zero-based growth row, support mask. High means >0; low means <=0.
REQUIRED_HIGH = ((0, 50), (2, 41), (3, 49), (5, 28))
REQUIRED_LOW = ((1, 49),)


@lru_cache(maxsize=1)
def verify_five_supports():
    ring = Ring(tuple('abcdefghijkl') + ('T', 'q', 'p'))
    a,b,c,d,e,f,g,h,i,j,k,l,T,q,p = [ring.variable(name) for name in ring.names]
    P=1+a*i; Q=1+b*g; T0=1+c*d
    D41=P+j*f; DA=P+k*h; hp=h+g*l; DB=Q+hp*k; r5=1-g+h
    U0=T0*(1+i-k)+j*(f-e)
    V=U0+(k*T0+j*e)*r5
    F=D41*(1-g)-h*(j*(d-e)-k)
    G=D41+c*((d-e)*P+f*k)
    H=(1+d)*DA+e*(h*j-g*P)+f*(j+k*g)
    J=DB+a*(i-j)*Q
    K=(1+d)*DB-(e*hp+f*Q)*(i-j)
    Z2=1+b+l-b*r5; Z5=r5+g*(1+b+l)
    V30=Q*U0+(k*T0+j*e)*Z5
    residents={
        30:{1:T0*Z2,2:Q*(1+c*(d-e+f))+c*e*Z5,3:Q*(T0-e+f)+e*Z5,4:T0*Z5},
        12:{2:1+c*(d-e+f),3:T0-e+f},
        14:{1:(1+b+l)*T0,2:1+c*(d-e+f),3:T0-e+f},
        28:{2:1+c*(d-e+f)+c*e*r5,3:T0-e+f+e*r5,4:T0*r5},
        41:{0:D41+a*(j*(d-e)-k),3:D41+(d-e)*P+f*k,5:D41+j*(d-e)-k},
        49:{0:DA-a*(j+k*g),4:DA+h*j-g*P,5:DA-j-k*g},
        50:{1:DB+(b*h-l)*(i-j),4:DB-hp*(i-j),5:DB+(i-j)*Q},
    }
    growth={
        30:{0:(1-a)*T0*Q,5:V30},
        12:{0:(1-a)*T0,1:(1+b+l)*T0,4:r5*T0,5:U0},
        14:{0:(1-a)*T0,4:(r5+g*(1+b+l))*T0,5:U0},
        28:{0:(1-a)*T0,1:(1+b+l-b*r5)*T0,5:V},
        41:{1:(1+b+l)*D41-l*(D41+j*(d-e)-k),2:G,4:F},
        49:{1:DA-b*(h*j-g*P)+l*(j+k*g),2:(1-c)*DA,3:H},
        50:{0:J,2:(1-c)*DB,3:K},
    }
    denominators={12:T0,14:T0,30:T0*Q,28:T0,41:D41,49:DA,50:DB}
    matrix=[[-1,0,0,0,0,a],[0,-1,0,0,-b,-l],[0,0,-1,c,0,0],
            [0,0,-d,-1,e,-f],[0,g,0,0,-1,-h],[-i,0,0,j,k,-1]]
    rates=[-sum(row,ring(0)) for row in matrix]
    checked=[]

    def identity(name, value):
        if value.terms:
            raise ValueError('Failed exact polynomial identity: '+name)
        checked.append(name)

    for support,point in residents.items():
        den=denominators[support]
        if not den.terms or any(coefficient<=0 for coefficient in den.terms.values()):
            raise ValueError('Positive determinant certificate failed')
        live=tuple(point)
        determinant=ring(0)
        for order in permutations(range(len(live))):
            inversions=sum(order[r]>order[s] for r in range(len(order)) for s in range(r+1,len(order)))
            product=ring((-1)**inversions)
            for row,column in enumerate(order):
                product=product*(-matrix[live[row]][live[column]])
            determinant=determinant+product
        identity(f'determinant {support}',determinant-den)
        for row in range(6):
            actual=rates[row]*den+sum((matrix[row][col]*value for col,value in point.items()),ring(0))
            expected=ring(0) if row in point else growth[support][row]
            identity(f'face {support} growth {row+1}',actual-expected)

    identity('30 resident2 numerator',Z2-(Q+l-b*h))
    identity('30 infeasibility identity',(b*h-l)*(j+k*g)-b*g*DA-(b*(h*j-g*P)-l*(j+k*g)))
    N=G*H*J*V+(c-1)*(a-1)*(H*DB-K*DA)*(k*T0+j*e)*F
    cleared=G*r5*H*J*V+F*(c-1)*(a-1)*(H*DB-K*DA)*(V-U0)
    identity('first weight inequality clearing',cleared-r5*N)

    # A suffix s means multiplication by c, avoiding rational coefficients.
    I=i-j; M=h*j-g*P; W=j+k*g; L=k+j*q; E=q*M+p*W
    R1=DA-a*W; Jb=1+a*I
    G0=P*(1-c*q)+p*(j+c*k)
    V0=1+i-k+j*(p-q)+L*r5
    H0s=DA+c*E; K0s=DB-c*(q*hp+p*Q)*I
    Fcs=c*(1-g)*P+h*(j+k*c)
    F0s=c*(1-g)*p+h*(c*q-1)
    L0s=H0s*DB-K0s*DA
    Hs=(c-1)*DA+T*H0s
    Ks=(c-1)*DB+T*K0s
    Fs=Fcs+T*j*F0s

    def transformed_scaled(poly):
        grouped=poly.substitute('e',q*T).substitute('f',p*T).by_degree('d')
        degree=max(grouped)
        return sum((coefficient*(T-1)**power*c**(degree-power)
                    for power,coefficient in grouped.items()),ring(0)),degree

    for name,old,new in [('G',G,T*G0*c),('V',V,T*V0*c),
                         ('H',H,Hs),('K',K,Ks),('F',F,Fs)]:
        converted,degree=transformed_scaled(old)
        if degree!=1: raise ValueError('Unexpected transformation degree')
        identity('row-four transformation '+name,converted-new)
    N0s=c*G0*J*V0*(c-1)*DA+(c-1)*(a-1)*L0s*L*Fcs
    N1s=c*G0*J*V0*H0s+(c-1)*(a-1)*L0s*L*j*F0s
    transformed_N=c*(T*G0)*Hs*J*(T*V0)+(c-1)*(a-1)*(Hs*DB-Ks*DA)*(T*L)*Fs
    identity('affine first gap',transformed_N-T**2*(N0s+T*N1s))

    B0s=c*(k-j)+j
    u=k-1-i-j*(p-q); v=1+c*(p-q)
    identity('positive Fc',Fcs-(c*P+c*M+h*B0s))
    identity('positive B0',B0s-(c*(1+I+u)+j*v))
    identity('growth comparison',h*G0-(p*Fcs-P*F0s))
    identity('V comparison',V0-L*(h-g)-(1+i+j*p))
    identity('first strict comparison',P*(h-g)-h*(a-1)*i-h*(1+I)-M)
    identity('second strict comparison',(P-j)*Jb-P*(a-1)*I-(P-j+I*Jb))
    identity('threshold identity 1',W+k*M+I*DA-i*R1)
    identity('threshold identity 2',W*Jb+k*M-j*R1)

    def threshold(poly):
        groups=poly.by_degree('b')
        if max(groups)>1: raise ValueError('Expected affine dependence on b')
        return groups.get(0,ring(0))*M+groups.get(1,ring(0))*(DA+l*W)

    identity('threshold J',threshold(J)-hp*j*R1)
    identity('threshold L0',threshold(L0s)-hp*i*R1*(c*E))
    threshold_bracket=c*G0*V0*H0s+(c-1)*(a-1)*i*(c*E)*L*F0s
    identity('threshold N1',threshold(N1s)-hp*j*R1*threshold_bracket)
    E2s=c*(E+p*I*DA)
    Ss=c*G0*V0*H0s*Jb+(c-1)*(a-1)*j*L*F0s*E2s
    identity('affine b slope',N1s.by_degree('b').get(1,ring(0))-g*Ss)
    identity('slope cancellation',i*H0s*Jb-j*E2s-i*DA*Jb-I*M*c*(P*q-p*k))
    positive_expansion=(c*(P*DA+P*M)+h*B0s*DA
        +c*q*M*(Fcs+c*k*h)
        +c*p*(c*P*W+c*M*(j+k)+h*B0s*W))
    identity('positive slope remainder',Fcs*H0s+F0s*k*M*c-positive_expansion)
    return {'principal_determinants':7,'resident_and_growth_identities':42,
            'other_identities':len(checked)-49,'identities':checked,
            'arithmetic':'exact integer polynomial dictionaries',
            'root_growth_guards':{'positive':REQUIRED_HIGH,'nonpositive':REQUIRED_LOW}}


def _excludes_base(key,active,record):
    """Recognize precisely the signed, feasible selector proved in the note.

    The caller supplies its propagated active_record, which certifies positive
    resident feasibility of every active support. It must also establish a
    positive full equilibrium and strictly positive selected mixture weights.
    """
    if not isinstance(key,tuple) or len(key)!=2 or any(type(value) is not int for value in key):
        return False
    if not isinstance(active,(tuple,list)) or any(type(value) is not int for value in active):
        return False
    if key!=KEY or tuple(active) not in SUPPORTS:
        return False
    if not isinstance(record,(tuple,list)) or len(record)!=3:
        return False
    scope,high,low=record
    if type(scope) is not int or scope<0 or scope>=1<<64:
        return False
    if any(not isinstance(flags,(tuple,list)) or len(flags)!=6 for flags in (high,low)):
        return False
    if any(type(value) is not int or value<0 or value>=1<<64 for flags in (high,low) for value in flags):
        return False
    if any((high[row]&low[row]) for row in range(6)):
        return False
    if any(not(scope>>support&1) for support in active):
        return False
    # Positive resident coordinates require these Cramer-sign facts. The
    # active_record constructor inserts and propagates precisely these bits.
    if any(not(high[row]>>(support^(1<<row))&1)
           for support in active for row in range(6) if support>>row&1):
        return False
    if any(not(high[row]>>support&1) for row,support in REQUIRED_HIGH):
        return False
    if any(not(low[row]>>support&1) for row,support in REQUIRED_LOW):
        return False
    verify_five_supports()
    return True



def excludes(key, active, record):
    """Relabel the canonical extension to the displayed theorem coordinates."""
    if type(key) is not tuple or len(key) != 2 or any(type(v) is not int for v in key):
        return False
    if key != KEY or not isinstance(active, (tuple, list)):
        return False
    if any(type(s) is not int or not 1 <= s < 63 for s in active):
        return False
    if not 1 <= len(active) <= 6:
        return False
    if tuple(active) != tuple(sorted(set(active))):
        return False
    if not isinstance(record, (tuple, list)) or len(record) != 3:
        return False
    scope, high, low = record
    if type(scope) is not int or not 0 <= scope < 2**64:
        return False
    if any(not isinstance(flags, (tuple, list)) or len(flags) != 6 for flags in (high, low)):
        return False
    if any(type(v) is not int or not 0 <= v < 2**64 for flags in (high, low) for v in flags):
        return False
    if any(high[row] & low[row] for row in range(6)):
        return False
    if any(not(scope >> s & 1) for s in active):
        return False
    if any(not(high[row] >> (s ^ (1 << row)) & 1)
           for s in active for row in range(6) if s >> row & 1):
        return False
    order = (0, 2, 1, 3, 4, 5)
    def mask(s):
        return sum(1 << i for i, j in enumerate(order) if s >> j & 1)
    def flags(v):
        return sum(1 << mask(s) for s in range(64) if v >> s & 1)
    changed = (flags(scope), tuple(flags(high[j]) for j in order), tuple(flags(low[j]) for j in order))
    physical, hi, lo = changed
    # These two feasible faces are incompatible with nonpositive species-2
    # growth at 49. No mixture or price inequality is needed for this branch.
    if (all(physical >> s & 1 for s in (30,49)) and lo[1] >> 49 & 1
            and all(hi[row] >> (s ^ (1 << row)) & 1
                    for s in (30,49) for row in range(6) if s >> row & 1)):
        verify_five_supports()
        return True
    return _excludes_base(key, tuple(sorted(mask(s) for s in active)), changed)


def excludes_root(key, record):
    """The physical-face contradiction is independent of a selected mixture.

    Canonical support 30 is unchanged by the displayed permutation. Testing
    this singleton dispatches only the incompatible-faces branch, never the
    five-support mixture lemma. It must already be physical in the root.
    """
    return excludes(key, (30,), record)


def certifies(pattern,active,record):
    return pattern==PATTERN and excludes(KEY,active,record)


check_identities=verify_five_supports


if __name__=='__main__':
    print(json.dumps(verify_five_supports(),indent=2))
