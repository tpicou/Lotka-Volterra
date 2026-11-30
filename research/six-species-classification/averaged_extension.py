"""Three optional interactions in the averaged-population cone; see AVERAGED-EXTENSION.md.

Only the exact canonical profile and explicitly described support families apply.
"""
from pathlib import Path
from functools import lru_cache
from itertools import permutations,combinations,product
import sys,json
HERE=Path(__file__).resolve().parent
PUBLIC=Path(__file__).resolve().parent;sys.path.insert(0,str(PUBLIC))
from exact_polynomials import Ring
from check_scoped_portfolios import pattern_from_masks
from anchored_graph import canonical_masks
SOURCE=(7,15,23);TERMINAL=(44,45,46);FIXED=(27,57)
COMMON_FAMILIES=tuple(sorted(tuple(sorted((*ss,*tt,*FIXED)))
    for ns in range(1,4) for ss in combinations(SOURCE,ns)
    for nt in range(1,4) for tt in combinations(TERMINAL,nt)))
def require(ok,label):
    if not ok:raise ValueError(label)
@lru_cache(None)
def bindings():
    out={}
    for m,n,p in product((False,True),repeat=3):
        literal=['---000','0-++0'+('+'if p else'0'),'+0-'+('+'if n else'0')+'0+','0-0-+-','+'+('-'if m else'0')+'0--0','000+0-']
        key=canonical_masks(literal);target=pattern_from_masks(*key).split('/')
        perm=next(pp for pp in permutations(range(6)) if all(literal[ii][jj]==target[pp[ii]][pp[jj]] for ii in range(6) for jj in range(6)))
        if key in out:raise ValueError('Duplicate profile')
        def moved(s):return sum(1<<perm[ii] for ii in range(6) if s>>ii&1)
        out[key]=dict(m=m,n=n,p=p,profile='/'.join(literal),pattern='/'.join(target),profile_to_canonical=perm,
            families=tuple(sorted(tuple(sorted(moved(s) for s in fam)) for fam in COMMON_FAMILIES)))
    return out
@lru_cache(maxsize=1)
def verify():
    checks=[]
    def eq(x,y,label):
        require(not(x-y).terms,label);checks.append(label)
    ring=Ring(tuple('abcdefghijklmnop'))
    a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p=[ring.variable(v) for v in ring.names]
    rows=[[-1,-a,-b,0,0,0],[0,-1,c,d,0,p],[e,0,-1,n,0,f],[0,-g,0,-1,h,-i],[j,-m,0,-k,-1,0],[0,0,0,l,0,-1]]
    rows=[[ring(x) if type(x)is int else x for x in row] for row in rows]
    r=[-sum(row,ring(0)) for row in rows]
    def det(mat):
        ans=ring(0)
        for pp in permutations(range(len(mat))):
            term=ring((-1)**sum(pp[ii]>pp[jj] for ii in range(len(mat)) for jj in range(ii+1,len(mat))))
            for ii,jj in enumerate(pp):term*=mat[ii][jj]
            ans+=term
        return ans
    P=1+b*e;D0=P+a*c*e;K=1+i*l;v=n+f*l;dplus=d+p*l
    expected={7:D0,15:D0+g*(d*P+c*n),23:D0,27:1+d*g+h*k+a*d*h*j+d*h*m,44:K,45:P*K,46:K+g*(c*v+dplus),57:K+h*k}
    faces={}
    for mask,expected_den in expected.items():
        live=[ii for ii in range(6) if mask>>ii&1];mat=[[-rows[ii][jj] for jj in live] for ii in live]
        den=det(mat);X=[ring(0) for _ in range(6)]
        eq(den,expected_den,f'determinant{mask}')
        for col,idx in enumerate(live):
            X[idx]=det([[r[row] if jj==col else mat[ii][jj] for jj in range(len(live))] for ii,row in enumerate(live)])
        G=[r[ii]*den+sum((rows[ii][jj]*X[jj] for jj in range(6)),ring(0)) for ii in range(6)]
        for ii in live:eq(G[ii],ring(0),f'resident{mask}/{ii}')
        faces[mask]=(den,X,G)
    den,X,G=faces[27]
    eq(X[3]-den,g*(c+p)+h*j*(a*(c+p)+b)+h*m*(c+p)+i,'middle_Y_positive')
    eq(G[5],den+l*(X[3]-den),'middle_GB')
    eq(X[1],(1-c-p)*den+d*(X[3]-den),'middle_beta')
    den,X,G=faces[57]
    eq(X[0],(1+a+b)*den,'last_x0')
    eq(X[3]-den,g+h*(j*(a+b)+m),'last_z_positive')
    eq(G[2],(1+e*(a+b))*den+v*(X[3]-den),'last_GD_positive')
    eq(-G[1],(c-1)*den-dplus*(X[3]-den),'last_ID')
    den,X,G=faces[45]
    eq(K*(X[3]-den),(g-h)*den,'terminal45_y')
    eq(P*(X[0]-den),a*den-b*v*(X[3]-den),'terminal45_x0')
    eq(P*G[1],D0*den+(c*v+dplus*P)*(X[3]-den),'terminal45_GC')
    eq(-G[4],k*(X[3]-den)-(1+m)*den-j*(X[0]-den),'terminal45_VC')
    eq(faces[44][2][0],faces[45][1][0],'terminal45_physical_implies_positive44_row0')
    eq(faces[44][2][0],(P+a)*K-b*v*(g-h),'terminal44_row0')
    den,X,G=faces[46]
    eq(G[0],D0*K+g*c*v+g*P*dplus+h*(a*(c*v+dplus)+b*v),'terminal46_strict_row0')
    # These polynomial identities hold for any averages satisfying the stated
    # resident-row equations; they therefore do not assume individual source
    # invasion signs or individual terminal invasion signs.
    ring=Ring(('a','b','c','d','e','f','g','h','i','j','k','l','m','n','p','R','S','V','A0','A2','u','XA','D','VB','X','delta','Delta0','q','y','T0','Y','z','C1'))
    a,b,c,d,e,f,g,h,i,j,k,l,m,n,p,R,S,V,A0,A2,u,XA,D,VB,X,delta,Delta0,q,y,T0,Y,z,C1=[ring.variable(v) for v in ring.names]
    P=1+b*e;D0=P+a*c*e;K=1+i*l;v=n+f*l;dplus=d+p*l
    row0=a*R-(A0-1)-b*(A2-1)
    row1=R+c*(A2-1)-d*(1-S)-p
    row2=e*(A0-1)-(A2-1)-f-n*(1-S)
    eq(P*row1+c*row2+c*e*row0,R*D0-(d*P+c*n)*(1-S)-c*f-P*p,'aggregate_source_identity')
    G3=1+i+g*R-S+h*(V-1)
    eq(h*(1-V)-g*R,1+i-S-G3,'aggregate_source_h_comparison')
    EB=e*a*u-P*XA-n*D
    GA=(j*a+m)*u-j*b*XA+k*D+VB-V
    G3=g*u+D+h*(V-VB)
    eq(e*h*GA+e*G3-j*h*EB,j*h*XA+(e*(h*k+1)+j*h*n)*D+e*g*u+e*h*m*u,'compensated_source_gain')
    GD=X+e*Delta0+v*delta;VC=j*Delta0+m*C1-k*delta-V
    eq(j*GD-e*VC,j*X+(j*v+e*k)*delta+e*V-e*m*C1,'terminal_last_gain')
    G0=P+a*q-b*v*y;GC=q-c*e+(c*v+dplus)*y
    eq(b*GC+c*G0,(b+a*c)*q+c+b*dplus*y,'aggregate_terminal_gain')
    eq(g*G0,g*P+a*h+(a*K-b*v*g)*y+a*(g*q-h-K*y),'aggregate_terminal_y')
    eq((b+a*c)*P-b*D0,a*c,'terminal_coefficient_gap')
    UA=l*T0-1;GB=1+l*Y;ID=c-1-dplus*z
    eq(T0*GB-UA*Y,T0+Y,'source_middle_rate5_gap')
    eq(c-1-ID,dplus*z,'last_rate1_gap')
    eq(a*(e*h*GA+e*G3-j*h*EB)-m*h*EB,
       a*(j*h*XA+(e*(h*k+1)+j*h*n)*D+e*g*u)+m*h*(P*XA+n*D),
       'stronger_source_compensation')
    # GD,VC above are the literal terminal comparison expressions.
    eq((a*j+m)*GD-a*e*VC,
       a*(j*X+(j*v+e*k)*delta+e*V)+m*(GD-a*e*C1),
       'compensated_terminal_pair')
    return dict(status='PASS',exact_identities=len(checks),labels=checks,
        cases=[dict(key=f'{key[0]:x}:{key[1]:x}',**val) for key,val in bindings().items()],
        common_families=COMMON_FAMILIES,domain='a,...,l>0; m,n,p>=0; all occupied residents strictly positive')

def eligible(key,active,record):
    if type(key)is not tuple or len(key)!=2 or any(type(v)is not int for v in key) or key not in bindings():return False
    if not isinstance(active,(tuple,list)) or any(type(v)is not int for v in active) or tuple(active) not in bindings()[key]['families']:return False
    if not isinstance(record,(tuple,list)) or len(record)!=3:return False
    scope,hi,lo=record
    if type(scope)is not int or not 0<=scope<1<<64:return False
    if any(not isinstance(z,(tuple,list)) or len(z)!=6 for z in (hi,lo)):return False
    if any(type(v)is not int or not 0<=v<1<<64 for z in (hi,lo) for v in z):return False
    if any(a&b for a,b in zip(hi,lo)):return False
    if any(not(scope>>ss&1) for ss in active):return False
    if any(not(hi[ii]>>(ss^(1<<ii))&1) for ss in active for ii in range(6) if ss>>ii&1):return False
    return True
def excludes(key,active,record):
    if not eligible(key,active,record):return False
    verify();return True

if __name__=='__main__':
    result=verify();Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n');print('PASS',result['exact_identities'],'identities',len(COMMON_FAMILIES),'families per profile')
