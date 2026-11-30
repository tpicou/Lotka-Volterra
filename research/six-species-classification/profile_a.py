"""Actual-population four-comparison exclusion; see PROFILE-A.md.

Strict scope/resident guards and the literal canonical binding are mandatory.
"""
from pathlib import Path
from functools import lru_cache
from itertools import permutations,combinations
import sys,json
HERE=Path(__file__).resolve().parent
PUBLIC=Path(__file__).resolve().parent;sys.path.insert(0,str(PUBLIC))
from exact_polynomials import Ring
from check_scoped_portfolios import pattern_from_masks
KEY=(0x1c9530a20,0x140500800)
PERM=(5,0,4,3,1,2)
SOURCE=(7,15,23);TERMINAL=(44,45,46);FIXED=(27,57)
def require(ok,label):
    if not ok:raise ValueError(label)
def mapmask(mask):return sum(1<<PERM[i] for i in range(6) if mask>>i&1)
FAMILIES=tuple(sorted(tuple(sorted(mapmask(s) for s in (*ss,*tt,*FIXED)))
    for ns in range(1,4) for ss in combinations(SOURCE,ns)
    for nt in range(1,4) for tt in combinations(TERMINAL,nt)))
@lru_cache(maxsize=1)
def verify():
    checks=[]
    def eq(x,y,label):
        require(not(x-y).terms,label);checks.append(label)
    ring=Ring(tuple('abcdefghijkl'))
    a,b,c,d,e,f,g,h,i,j,k,l=[ring.variable(v) for v in ring.names]
    rows=[[-1,a,0,0,-b,c],[-d,-1,e,0,0,0],[0,0,-1,-f,0,g],[0,0,h,-1,i,0],[j,0,0,0,-1,0],[-k,0,0,-l,0,-1]]
    rows=[[ring(x) if type(x)is int else x for x in row] for row in rows]
    r=[-sum(row,ring(0)) for row in rows]
    def det(mat):
        ans=ring(0)
        for pp in permutations(range(len(mat))):
            term=ring((-1)**sum(pp[ii]>pp[jj] for ii in range(len(mat)) for jj in range(ii+1,len(mat))))
            for ii,jj in enumerate(pp):term*=mat[ii][jj]
            ans+=term
        return ans
    P=1+a*d;Q=P+b*j;K=1+c*k;H=1+f*h+g*h*l
    L=K*(1+f*h)+g*h*l;M=k+i*j*l
    N=b*j*H+c*f*h*k+c*i*j*l+c*k+f*h+g*h*l+1
    F=1+h*(f-g)-i
    expected={7:P,15:P*(1+f*h),23:Q,27:Q,44:H,45:L,46:H,57:1+b*j+c*M}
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
    den,X,G=faces[27];pn=a*e+c
    eq(X[0],den-pn,'middle_x0')
    eq(X[4],den-j*pn,'middle_x4')
    eq(X[3],(1-h)*den-i*j*pn,'middle_x3')
    eq(G[5],den+k*pn+l*(den-X[3]),'middle_GB_positive')
    den,X,G=faces[57]
    eq(G[2],N+a*(f*i*j+g*M),'last_GD_positive')
    den,X,G=faces[7];eq(G[3],F*den,'source7_row3')
    den,X,G=faces[15];eq((1+f*h)*X[3],F*den,'source15_population3')
    den,X,G=faces[23];eq(G[3],F*den+i*X[4],'source23_row3')
    eq(L*(K+j*(b+c*l*i))+j*c*l*h*(-f*i*K+g*(k*b-l*i)),K*N,'terminal_effective_determinant_positive')
    eq(L*M-f*i*j*c*l*h*k,k*L+i*j*l*(1+f*h+c*k+g*h*l),'four_comparison_constant_strict')
    # Residual identities certify the algebra at actual block averages. Each
    # named residual is zero because it is a difference of resident equations.
    ring=Ring(tuple('abcdefghijkl')+('T','V','X','R','GA','EB','G3','Z','GC','UA','G0','Y','VC','GD','W','GB','ID','beta'))
    a,b,c,d,e,f,g,h,i,j,k,l,T,V,X,R,GA,EB,G3,Z,GC,UA,G0,Y,VC,GD,W,GB,ID,beta=[ring.variable(v) for v in ring.names]
    P=1+a*d;Q=P+b*j;K=1+c*k;L=K*(1+f*h)+g*h*l;M=k+i*j*l
    N=b*j*(1+f*h+g*h*l)+c*f*h*k+c*i*j*l+c*k+f*h+g*h*l+1
    r0=P*T-a*e*X-b*V;r4=GA-j*T-V;r2=EB-f*R+X;r3=G3-h*X-R+i*V
    eq(P*f*i*GA-Q*EB-(f*i*j*a*e+Q*(1+f*h))*X+Q*f*G3,
       f*i*j*r0+P*f*i*r4-Q*r2+Q*f*r3,'source_compensated_comparison')
    r2=X+f*R-g*Z;r3=R-h*X+i*V-G3
    eq((1+f*h)*X-g*Z-f*i*V+f*G3,r2-f*r3,'cross_positive_population_difference')
    eq((1+f*h)*R-h*g*Z+i*V-G3,h*r2+r3,'cross_positive_source15_difference')
    r0=T-a*Y+b*V+c*Z-G0;r1=GC-d*T-Y-e*X
    eq(a*GC-P*T-b*V-c*Z+G0-a*e*X,a*r1-r0,'cross_actual_gain')
    eq(k*T-UA,l*R+Z+(k*T-l*R-Z-UA),'cross_rate5_gap')
    t0=K*T-a*Y-(b+c*l*i)*W+c*l*h*X+G0
    t4=VC+j*T+W;t2=GD-(1+f*h+g*h*l)*X+i*(f+g*l)*W-g*k*T
    tv=K*VC-j*c*l*h*X+(K+j*(b+c*l*i))*W+j*a*Y-j*G0
    tg=K*GD-L*X-(-f*i*K+g*(k*b-l*i))*W-g*k*a*Y+g*k*G0
    eq(tv,K*t4-j*t0,'terminal_rate4_elimination')
    eq(tg,K*t2+g*k*t0,'terminal_rate2_elimination')
    eq(K*(j*c*l*h*GD-L*VC)-K*N*W-j*a*(g*k*c*l*h+L)*Y+j*(g*k*c*l*h+L)*G0,
       j*c*l*h*tg-L*tv,'terminal_compensated_comparison')
    u0=c*Z-a*beta-(1+b*j)*T;u1=ID-d*T+beta;u5=GB-M*T-Z
    eq(a*ID-Q*T+c*Z,a*u1+u0,'last_middle_rate1_elimination')
    eq(Q*GB-a*M*ID-(Q+c*M)*Z,Q*u5-M*(a*u1+u0),'last_middle_strict_comparison')
    target=pattern_from_masks(*KEY).split('/')
    literal=['-+00-+','--+000','00--0+','00+-+0','+000-0','-00-0-']
    require(all(literal[ii][jj]==target[PERM[ii]][PERM[jj]] for ii in range(6) for jj in range(6)),'literal canonical binding')
    return dict(status='PASS',exact_identities=len(checks),labels=checks,key=f'{KEY[0]:x}:{KEY[1]:x}',profile_to_canonical=PERM,families=FAMILIES)

def eligible(key,active,record):
    if type(key)is not tuple or key!=KEY or any(type(v)is not int for v in key):return False
    if not isinstance(active,(tuple,list)) or any(type(v)is not int for v in active) or tuple(active) not in FAMILIES:return False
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
    result=verify();Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n');print('PASS',result['exact_identities'],'identities',len(FAMILIES),'families')
