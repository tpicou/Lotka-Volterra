"""Exact independent audit of the extra-60 compensated pairs.

Every face is reconstructed with Cramer's rule from the literal full matrix.
This is an exact identity check supporting EXTRA60-PROOF.md, not a class
certificate, solver proof, or proof of complete root coverage.
"""
from pathlib import Path
from itertools import combinations
import hashlib, json, sys
HERE=Path(__file__).resolve().parent
REPO=HERE.parents[4]
sys.path.insert(0,str(REPO/'output/lv-tools'))
import sympy as s

a,b,c,d,e,f,g,h,i,j,k,l,m,n,p=s.symbols('a b c d e f g h i j k l m n p')
M=s.Matrix([[-1,-a,-b,0,0,0],[0,-1,c,d,0,p],
    [e,0,-1,n,0,f],[0,-g,0,-1,h,-i],[j,-m,0,-k,-1,0],[0,0,0,l,0,-1]])
r=-M*s.ones(6,1)
P=1+b*e; D0=P+a*c*e; K=1+i*l; v=n+f*l; dp=d+p*l
DEN={7:D0,15:D0+g*(d*P+c*n),23:D0,
    27:1+d*g+h*k+a*d*h*j+d*h*m,
    41:K,44:K,45:P*K,46:K+g*(c*v+dp),57:K+h*k,60:K+h*k}
checks=[]
def eq(label,left,right=0):
    diff=s.cancel(left-right)
    if diff!=0: raise ValueError((label,str(diff)))
    checks.append(label)

faces={}; growths={}
for mask in sorted(DEN):
    live=[z for z in range(6) if mask>>z&1]
    mat=-M.extract(live,live); rhs=r.extract(live,[0])
    den=s.factor(mat.det())
    eq(f'determinant {mask}',den,DEN[mask])
    point=s.zeros(6,1)
    for col,row in enumerate(live):
        rep=mat.copy(); rep[:,col]=rhs
        point[row]=s.cancel(rep.det()/den)
    gg=(r+M*point).applyfunc(s.cancel)
    for row in live: eq(f'resident {mask}/{row}',gg[row])
    for row in set(range(6))-set(live): eq(f'absent {mask}/{row}',point[row])
    faces[mask]=point; growths[mask]=gg
    print('PASS literal face',mask,flush=True)

B=faces[27]; D=faces[57]
z=D[3]-1; Y=B[3]-1; GD=growths[57][2]; EB=-growths[27][2]
eq('Y positive numerator',(Y*DEN[27]),g*(c+p)+h*j*(a*(c+p)+b)+h*m*(c+p)+i)
eq('z positive numerator',z*DEN[57],g+h*(j*(a+b)+m))
eq('GD greater than ea',GD-e*a,1+e*b+v*z)

for mask in (7,15,23):
    A=faces[mask]; GA=growths[mask][4]; G3=growths[mask][3]
    XA=A[2]; u=B[1]-A[1]; Delta=B[3]-A[3]
    eq(f'source {mask} EB decomposition',EB,e*a*u-P*XA-n*Delta)
    eq(f'source {mask} compensated identity',
        a*e*h*GA+a*e*G3-h*(a*j+m)*EB,
        a*(j*h*XA+(e*(h*k+1)+j*h*n)*Delta+e*g*u)
            +m*h*(P*XA+n*Delta))

q46=1-faces[46][1]
eq('q46 positive numerator',q46*DEN[46],h*(c*v+dp)+K*c*e)

for mask in (44,45,46,60):
    C=faces[mask]; X=C[2]; C1=C[1]
    delta=D[3]-C[3]; Wdiff=D[4]-C[4]; Delta0=D[0]-C[0]
    VC=-growths[mask][4]
    eq(f'terminal {mask} growth difference',GD,X+e*Delta0+v*delta)
    eq(f'terminal {mask} row4 difference',VC,j*Delta0+m*C1-k*delta-Wdiff)
    eq(f'terminal {mask} row3 difference',K*delta,g*C1+h*Wdiff)
    eq(f'terminal {mask} strengthened comparison',
       (a*j+m)*GD-a*e*VC,
       a*(j*X+(j*v+e*k)*delta+e*Wdiff)+m*(GD-a*e*C1))
    if mask in (44,45,46): eq(f'terminal {mask} Wdiff',Wdiff,D[4])
    if mask!=46: eq(f'terminal {mask} q',1-C1,1)

eq('60 y formula',(faces[60][3]-1)*DEN[60],g+h*(m-j))
eq('60 delta positive numerator',(D[3]-faces[60][3])*DEN[60],h*j*(1+a+b))
eq('60 Wdiff positive numerator',(D[4]-faces[60][4])*DEN[60],K*j*(1+a+b))
eq('60 row4 zero',growths[60][4])
eq('41 y formula',(faces[41][3]-1)*K,g-h)
eq('41 invasion4 formula',growths[41][4],1+m+j*(a+b)-k*(faces[41][3]-1))
eq('41 to 57 physicality',D[4]*(K+h*k),K*growths[41][4])

# The newly found second-product repair. These are expanded independently
# from the literal face46 deficit and actual face27 loss, not copied from
# a solver answer or an assumed terminal comparison.
R,T=s.symbols('R T')
H=c*v+dp; E=c*(e+f)+p-R
remainder=(h-g*R-i-T)*H+i*(c*n+d+l*E)+T*(c*n+d)+(l*T-1)*(c*f+p)+E
eq('46 full positive remainder',DEN[46]*(q46-R),remainder)
eq('27 loss implies e+f>1',EB,f-1-e*(B[0]-1)-n*Y)
for mask in (44,46,60):
    C=faces[mask]; q=1-C[1]; y=C[3]-1
    eq(f'terminal {mask} row0 actual mean form',growths[mask][0],P+a*q-b*v*y)
    eq(f'terminal {mask} row1 actual mean form',
        b*growths[mask][1]+c*growths[mask][0],(b+a*c)*q+c+b*dp*y)

# An exact physical-41 counterexample to unguarded replacement by face57.
control_values={a:1,b:1,c:1,d:1,e:1,f:1,g:20,h:1,i:1,j:1,k:10,l:1,m:1,n:0,p:0}
control41=faces[41].subs(control_values); control57=faces[57].subs(control_values)
if not all(control41[row]>0 for row in (0,3,5)):raise ValueError('Control41 not physical')
if not control57[4]<0:raise ValueError('Control57 unexpectedly physical')
control=dict(parameters={str(z):int(vv) for z,vv in control_values.items()},
    face41=[str(x) for x in control41],face57=[str(x) for x in control57],
    growth4_at_41=str(growths[41][4].subs(control_values)),
    conclusion='A physical41 face alone does not imply physical57.')

# Negative controls: a missing source contribution and the old unadjusted
# terminal population cannot satisfy the literal equations.
negative=[]
for label,difference in (
    ('drop positive source contribution in 60 delta',
       (D[3]-faces[60][3])*DEN[60]-h*j*(a+b)),
    ('use unadjusted D4 in 60 terminal identity',
       (a*j+m)*GD-a*e*(-growths[60][4])-
       (a*(j*faces[60][2]+(j*v+e*k)*(D[3]-faces[60][3])+e*D[4])+m*GD)),
    ('omit K factor in 41 transfer',D[4]*(K+h*k)-growths[41][4])):
    residual=s.factor(difference)
    if residual==0:raise ValueError('Negative control accepted: '+label)
    negative.append(dict(label=label,rejected=True,residual=str(residual)))

sources=[tuple(ss) for q in range(1,4) for ss in combinations((7,15,23),q)]
terminals=[tuple(tt) for q in range(1,5) for tt in combinations((44,45,46,60),q)]
families=sorted(set(tuple(sorted((*ss,27,57,*tt))) for ss in sources for tt in terminals))
if len(families)!=105:raise ValueError('Unexpected first-product family count')
second_terminals=[tuple(tt) for q in range(1,4) for tt in combinations((44,46,60),q)]
both_families=sorted(set(tuple(sorted((*ss,27,57,*tt))) for ss in sources for tt in second_terminals))
if len(both_families)!=49 or sum(60 in ff for ff in both_families)!=28:
    raise ValueError('Unexpected second-product family count')
report=dict(status='PASS',scope='Exact identities and independent physicality control for extra60 local product proof; no full root coverage or class verdict.',
    exact_identities=len(checks),labels=checks,first_product_families=len(families),
    new_families_containing_60=sum(60 in ff for ff in families),
    all_first_product_families=families,both_product_families=len(both_families),
    new_both_product_families_containing_60=sum(60 in ff for ff in both_families),
    all_both_product_families=both_families,negative_controls=negative,physical41_control=control,
    script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
(HERE/'extra-faces-verification.json').write_text(json.dumps(report,indent=2)+'\n')
print('PASS',len(checks),'identities;',len(families),'first-product families;',len(negative),'negative controls')
