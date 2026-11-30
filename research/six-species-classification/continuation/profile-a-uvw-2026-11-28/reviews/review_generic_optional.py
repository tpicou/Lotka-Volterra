"""Root's independent generic-resident reconstruction of both UVW arguments.

This imports no author proof audit or certificate gate and closes no class.
"""
from pathlib import Path
import hashlib,json,sys,time
HERE=Path(__file__).resolve().parent;WORK=HERE.parent;REPO=WORK.parents[3]
AUTHOR=WORK.parent/'profile-a-w-2026-11-28/algebra/general-optional'
sys.path.insert(0,str(REPO/'output/lv-tools'))
import sympy as s
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
OUT=HERE/'generic-optional-independent-review.json'
report=dict(status='RUNNING',class_closure=False)
def save():OUT.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
def need(ok,why):
    if not ok:raise ValueError(why)
save()
try:
    started=time.monotonic()
    paths=[Path(__file__),AUTHOR/'PROOF.md',AUTHOR/'verify.py',AUTHOR/'verification.json',Path(sys.executable),Path(s.__file__)]
    inputs={str(p.resolve()):sha(p) for p in paths}
    audit=json.loads((AUTHOR/'verification.json').read_text())
    need(audit['status']=='PASS' and audit['exact_identities']==225 and not audit['class_closure'],'Author scope changed')
    for p,h0 in audit['source_sha256'].items():need(sha(p)==h0,'Changed author audit input')
    a,b,c,d,e,f,g,h,i,j,k,l,u,v,w,V,Z,R,t,y=s.symbols('a b c d e f g h i j k l u v w V Z R t y')
    M=s.Matrix([[-1,a,u,0,-b,c],[-d,-1,e,0,0,v],[0,0,-1,-f,0,g],
      [0,0,h,-1,i,0],[j,0,0,0,-1,0],[-k,0,0,-l,-w,-1]])
    growth=lambda x:M*(x-s.ones(6,1))
    P=1+a*d;Q=P+b*j;q=a*e+u;K=1+c*k;H=1+f*h+g*h*l;L=K*(1+f*h)+g*h*l
    Lu=L+g*k*u;theta=c*l*h-u;J=k+i*j*l+j*w;p=(q+a*v+c)/Q;q2=1+f-g
    N=b*j*H+c*f*h*k+c*i*j*l+c*k+f*h+g*h*l+1
    Nuw=N+u*(g*k+j*i*(f+g*l))+j*w*(c*(1+f*h)+g*u)
    def source(s3,s4,s5):
        x=q2-f*s3+g*s5
        delta=(q*(x-1)+b*(1-s4)+(c+a*v)*(s5-1))/P
        return s.Matrix([1+delta,1-d*delta+e*(x-1)+v*(s5-1),x,s3,s4,s5])
    zz=k*(1-t)+w
    C=s.Matrix([t,y,1+(i*(f+g*l)+g*zz)/H,1+(h*g*zz-i)/H,0,1+((1+f*h)*zz+l*i)/H])
    def face(mask):
        ids=[z for z in range(6) if mask>>z&1];x=s.zeros(6,1)
        sub=-M.extract(ids,ids);values=sub.inv()*(-M*s.ones(6,1)).extract(ids,[0])
        for z,val in zip(ids,values):x[z]=val
        return x,sub.det()
    checks=[]
    def eq(lhs,rhs,label):
        need(s.cancel(lhs-rhs)==0,'False reconstructed identity: '+label);checks.append(label)
    A,DA=face(23);B,DB=face(27);D,DD=face(57)
    GB,GD,GC=map(growth,(B,D,C))
    for mask,x in ((23,A),(27,B),(57,D)):
        for z in range(6):
            if mask>>z&1:eq(growth(x)[z],0,f'physical resident{mask}/{z}')
    eq(DA,Q,'face23 determinant');eq(DB,Q,'face27 determinant');eq(DD,1+b*j+c*J,'face57 determinant')
    eq(A[2],q2,'physical23 supplies q2')
    for z in (2,3,5):eq(GC[z],0,f'generic terminal resident{z}')
    eq(B[0],1-p,'literal fixedB0');eq(B[4],1-j*p,'literal fixedB4');eq(B[3],1-h-i*j*p,'literal fixedB3')
    eq(GB[5],1+(k+j*w)*p+l*(1-B[3]),'strict positive fixed growth5')
    eq(DD*GD[2],Nuw+a*(f*i*j+g*J),'strict positive fixed growth2')
    for case,S in [('source-pool',source(R,V,0)),('source23-39',source(0,V,Z))]:
        GS=growth(S);EB=-GB[2];US=-GS[5];X=C[2]-S[2];deltaZ=C[5]-S[5];deltaR=C[3]-S[3]
        for z in (0,1,2):eq(GS[z],0,f'{case} generic resident{z}')
        if case=='source-pool':
            eq(EB,f*(B[3]-S[3])-S[2],'source-pool S3 bound')
            eq(f*GS[3],(1+f*h)*S[2]+EB+f*i*(S[4]-B[4]),'source-pool S4 bound')
            first=(f*i*j*q+Q*(1+f*h))*S[2]-Q*f*GS[3]
            eq((1+f*h)*X,f*i*S[4]+g*C[5]-f*GS[3],'source-pool positive X')
            remainder=1+k*(1-C[0])+l*(1-S[3])+w*(1-S[4])
            eq(l*deltaR+deltaZ-w*S[4],remainder,'source-pool positive remainder')
        else:
            eq(S[2],q2+g*S[5],'source23-39 q2 decomposition')
            eq(GS[3],h*S[2]+B[3]+i*(S[4]-B[4]),'source23-39 S4 bound')
            first=(f*i*j*q+Q*(1+f*h))*q2+(f*i*j*(q*g+c+a*v)+Q*f*h*g)*S[5]-Q*f*GS[3]
            eq(h*X,C[3]+i*S[4]-GS[3],'source23-39 positive X')
            eq(g*deltaZ,X+f*C[3],'source23-39 positive Z')
            eq(H*C[3],H+h*g*(k*(1-C[0])+w)-i,'source23-39 terminal identity')
            remainder=(1-S[4])*H*C[3]+S[4]*(H+h*g*k*(1-C[0]))-GS[3]
            eq(h*g*(l*deltaR+deltaZ-w*S[4]),remainder,'source23-39 convex remainder')
        eq(P*f*i*GS[4]-Q*EB,first,case+' strict first gap')
        eq(US,k*(S[0]-C[0])-l*deltaR+w*S[4]-deltaZ,case+' exact loss')
        eq(a*GC[1]-P*(S[0]-C[0]),b*S[4]+(c+a*v)*deltaZ+q*X-GC[0],case+' strict cross gap')
    VC=-GC[4];ID=-GD[1]
    eq(GC[0],K*(D[0]-C[0])+a*C[1]-theta*C[2]+(b+c*(l*i+w))*D[4],'terminal residual including u and C1')
    eq(GD[2],H*C[2]-(i*(f+g*l)+g*w)*D[4]-g*k*(D[0]-C[0]),'terminal growth difference')
    eq(VC,j*(D[0]-C[0])-D[4],'terminal loss difference')
    eq(K*(j*theta*GD[2]-Lu*VC),K*Nuw*D[4]+j*a*K*H*C[1]-j*K*H*GC[0],'strict terminal gap derives theta')
    eq(a*ID,Q*(D[0]-B[0])-(c+a*v)*D[5],'fixed cross identity retains v')
    eq(Q*GB[5]-a*J*ID,(Q+(c+a*v)*J)*D[5],'strict fixed gap')
    gap=Lu*J-f*i*j*theta*k
    eq(gap,k*L+i*j*l*(1+f*h+c*k+g*h*l)+L*j*w+u*k*(g*J+f*i*j),'strict final positive gap')
    positive=[]
    for label,value in [('Nuw',Nuw),('Lu',Lu),('final gap',gap),('caseII S5 coefficient',f*i*j*(q*g+c+a*v)+Q*f*h*g)]:
        coeffs=s.Poly(s.expand(value),a,b,c,d,e,f,g,h,i,j,k,l,u,v,w).coeffs()
        base=s.Poly(s.expand(value.subs({u:0,v:0,w:0})),a,b,c,d,e,f,g,h,i,j,k,l).coeffs()
        need(all(x>0 for x in coeffs) and all(x>0 for x in base),'Missing strict base positivity: '+label)
        positive.append(label)
    wrong=[(B[0],1-(a*e+u+c)/Q),
      (GC[0],K*(D[0]-C[0])+a*C[1]-c*l*h*C[2]+(b+c*(l*i+w))*D[4]),
      (Q*GB[5]-a*J*ID,(Q+c*J)*D[5]),
      (K*(j*theta*GD[2]-Lu*VC),K*Nuw*D[4]-j*K*H*GC[0])]
    need(all(s.cancel(x-y)!=0 for x,y in wrong),'False control was not rejected')
    for p,h0 in inputs.items():need(sha(p)==h0,'Review source changed')
    report.update(status='PASS',findings=[],reviewer='root; not the author of the optional proof/audit',
      review_type='Independent literal generic-resident reconstruction and written strict-inequality review; no author audit imports.',
      exact_identities=len(checks),identity_labels=checks,positive_polynomials=positive,negative_controls=4,
      reviewed_scope='49 source7/15/23 selections plus7 source23/39 selections; u,v,w nonnegative and12 base magnitudes strictly positive.',
      reviewed_implications=['GB/GD are positive under physical B; saturated rows force US/EB>0.',
        'CaseI derives S3/S4<1. CaseII derives q2>0 only from selected physical23 and S4<1 from physicalB3.',
        'First gap yields GA>0, thenVC>0 andC0<1; no separate invasion guards.',
        'Both actual remainders are positive at all optional-zero boundaries; source39 requires no E5 bound.',
        'Cross comparison retains positiveqX and(c+av)Z; givesGC>0 thenID>0.',
        'Terminal residual retainsC1 and derives theta>0 before division becauseGD,VC,Lu are positive.',
        'All four strict comparisons multiply only positive rates; original block masses cancel exactly.',
        'Final polynomial has nonnegative optional coefficients and strictly positive base part.',
        'Affinity preserves actual normalized averages; only selected equilibria need physicality.',
        'Canonical gate binding, full roots, Lean verification and dynamical implication remain separate obligations.'],
      source_sha256=inputs,seconds=round(time.monotonic()-started,3))
    save();print(json.dumps(dict(status='PASS',identities=len(checks),negative_controls=4,seconds=report['seconds'])))
except BaseException as exc:
    report.update(status='FAIL',error_type=type(exc).__name__,error=str(exc));save();raise
