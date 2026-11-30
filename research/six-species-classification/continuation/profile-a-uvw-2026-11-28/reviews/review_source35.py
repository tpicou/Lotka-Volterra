"""Independent source35 proof review via generic resident differences."""
from pathlib import Path
import hashlib,json,sys,time
HERE=Path(__file__).resolve().parent;WORK=HERE.parent;REPO=WORK.parents[3]
sys.path.insert(0,str(REPO/'output/lv-tools'))
import sympy as s
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def need(ok,why):
    if not ok:raise ValueError(why)
def main():
    started=time.monotonic()
    a,b,c,d,e,f,g,h,i,j,k,l,u,v,w,z0,z2,z3,z4,y=s.symbols('a b c d e f g h i j k l u v w z0 z2 z3 z4 y')
    M=s.Matrix([[-1,a,u,0,-b,c],[-d,-1,e,0,0,v],[0,0,-1,-f,0,g],
      [0,0,h,-1,i,0],[j,0,0,0,-1,0],[-k,0,0,-l,-w,-1]])
    growth=lambda x:M*(x-s.ones(6,1))
    def face(mask):
        ids=[z for z in range(6) if mask>>z&1];x=s.zeros(6,1)
        values=(-M.extract(ids,ids)).inv()*(-M*s.ones(6,1)).extract(ids,[0])
        for z,value in zip(ids,values):x[z]=value
        return x
    A=face(35);D=face(57);E=face(53)
    H=1+f*h+g*h*l;P=1+a*d;q=a*e+u;J=k+i*j*l+j*w
    C=s.Matrix([0,y,1+(i*(f+g*l)+g*(k+w))/H,1+(h*g*(k+w)-i)/H,0,1+((1+f*h)*(k+w)+l*i)/H])
    Z=s.Matrix([z0,0,z2,z3,z4,1+k*(1-z0)+l*(1-z3)+w*(1-z4)])
    GA,GD,GE,GC,GZ=map(growth,(A,D,E,C,Z));checks=[]
    def eq(x,y,label):
        need(s.cancel(x-y)==0,label);checks.append(label)
    for mask,x in ((35,A),(57,D),(53,E)):
        for z in range(6):
            if mask>>z&1:eq(growth(x)[z],0,f'actual resident{mask}/{z}')
    for z in (2,3,5):eq(GC[z],0,f'generic terminal resident{z}')
    eq(GZ[5],0,'generic comparison resident5')
    N=b*j*H+c*f*h*k+c*i*j*l+c*k+f*h+g*h*l+1
    Nuw=N+u*(g*k+j*i*(f+g*l))+j*w*(c*(1+f*h)+g*u)
    eq((1+b*j+c*J)*GD[2],Nuw+a*(f*i*j+g*J),'strict positive D57 growth2')
    eq(g*(C[5]-A[5]),C[2]+f*C[3]-GA[2],'terminal5 difference strictly positive under source2 loss')
    eq(a*GC[1],P*A[0]+(c+a*v)*(C[5]-A[5])+q*C[2]-GC[0],'terminal1 positive from actual residual0')
    eq(a*g*GC[1],g*P*A[0]+(c+a*v)*(C[2]+f*C[3]-GA[2])+g*q*C[2]-g*GC[0],'denominator-free positive terminal1')
    eq(g*(Z[5]-A[5]),GZ[2]-GA[2]+Z[2]+f*Z[3],'generic5 difference')
    eq(k*(A[0]-Z[0]),Z[5]-A[5]+l*Z[3]+w*Z[4],'generic0 difference')
    eq(GZ[1],d*(A[0]-Z[0])+A[1]+e*Z[2]+v*(Z[5]-A[5]),'generic1 difference')
    positive=(d+k*v)*(GZ[2]-GA[2]+Z[2]+f*Z[3])+k*g*A[1]+k*g*e*Z[2]+g*d*l*Z[3]+g*d*w*Z[4]
    eq(k*g*GZ[1],positive,'denominator-free positive comparison1')
    for name,x in [('fixed57',D),('optional53',E)]:
        subs={z0:x[0],z2:x[2],z3:x[3],z4:x[4]}
        eq(Z.subs(subs)[5],x[5],name+' is an actual generic comparison')
        eq(positive.subs(subs),k*g*growth(x)[1],name+' positive row1 specialization')
    alpha,beta,gamma,eta=s.symbols('alpha beta gamma eta')
    mean=alpha*GA+beta*GD+gamma*GC+eta*GE
    eq(mean[2],alpha*GA[2]+beta*GD[2],'saturated2 forces strict source loss with beta positive')
    eq(mean[0],gamma*GC[0],'saturated0 forces terminal residual nonpositive')
    eq(mean[1],beta*GD[1]+gamma*GC[1]+eta*GE[1],'saturated1 contradicts three positive rates')
    wrong=[(g*(Z[5]-A[5]),GZ[2]+GA[2]+Z[2]+f*Z[3]),
      (k*(A[0]-Z[0]),Z[5]-A[5]+l*Z[3]),
      (a*GC[1],P*A[0]+c*(C[5]-A[5])+q*C[2]-GC[0]),
      (mean[2],alpha*GA[2])]
    need(all(s.cancel(x-y)!=0 for x,y in wrong),'False identity control accepted')
    base=WORK/'algebra/source35'
    author=json.loads((base/'verification.json').read_text())
    need(author['status']=='PASS' and author['class_closure'] is False,'Author local proof incomplete')
    for p,digest in author['source_sha256'].items():need(sha(p)==digest,'Author input changed')
    paths=[Path(__file__),base/'PROOF.md',base/'verify.py',base/'verification.json',Path(s.__file__),Path(sys.executable)]
    report=dict(status='PASS',findings=[],class_closure=False,exact_identities=len(checks),identity_labels=checks,negative_controls=4,
      review_type='Root independently derived the direct row1 contradiction; generic resident-difference audit imports no author implementation.',
      reviewed_scope='Source35 and fixed57 selected with positive masses; nonempty terminal44/46 selection; optional53 either absent or physical with positive mass; u,v,w nonnegative.',
      reviewed_implications=['Every selected resident5 is retained; all original source/terminal/fixed masses remain unchanged.',
        'D57 growth2 is strictly positive for all permitted optional boundaries.',
        'Saturated row2 forces growth2(source35)<0 because fixed57 mass is strictly positive.',
        'Saturated row0 forces terminal residual0 nonpositive.',
        'Terminal C0=C4=0 and actual common resident equations make growth1(C)>0.',
        'Generic comparison has resident5, population1 zero, nonnegative populations2/3/4 and growth2>=0.',
        'Its denominator-free row1 identity has strictly positive source-loss and source1 terms, so growth1>0.',
        'Both fixed57 and physical optional53 meet this generic comparison; absent53 requires no physicality.',
        'Saturated row1 contradicts a strictly positive terminal/fixed contribution and nonnegative optional contribution.',
        'No physical49, invasion-growth guard, theta condition, or source upper bound is an applicability premise.',
        'Canonical binding, complete coverage and Lean verification remain separate.'],
      source_sha256={str(p.resolve()):sha(p) for p in paths},seconds=round(time.monotonic()-started,3))
    (HERE/'source35-independent-review.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(status='PASS',identities=len(checks),negative_controls=4,seconds=report['seconds'])))
if __name__=='__main__':main()
