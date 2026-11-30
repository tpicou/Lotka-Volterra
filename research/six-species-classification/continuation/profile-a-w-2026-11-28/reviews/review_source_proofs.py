"""Independent review using generic resident solutions, not endpoint audit imports."""
from pathlib import Path
import hashlib,json,sys,time
HERE=Path(__file__).resolve().parent;WORK=HERE.parent;REPO=WORK.parents[3]
sys.path.insert(0,str(REPO/'output/lv-tools'))
import sympy as s
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()

def main():
    started=time.monotonic()
    a,b,c,d,e,f,g,h,i,j,k,l,w,v,z,t,y=s.symbols('a b c d e f g h i j k l w v z t y')
    M=s.Matrix([[-1,a,0,0,-b,c],[-d,-1,e,0,0,0],[0,0,-1,-f,0,g],
                [0,0,h,-1,i,0],[j,0,0,0,-1,0],[-k,0,0,-l,-w,-1]])
    growth=lambda x:M*(x-s.ones(6,1))
    P=1+a*d;Q=P+b*j;K=1+c*k;H=1+f*h+g*h*l
    L=K*(1+f*h)+g*h*l;J=k+i*j*l+j*w
    x=1+f-g-f*z
    delta=(a*e*(x-1)+b*(1-v)-c)/P
    S=s.Matrix([1+delta,1-d*delta+e*(x-1),x,z,v,0])
    R=1-t;Z=k*R+w
    C=s.Matrix([t,y,1+(i*(f+g*l)+g*Z)/H,1+(h*g*Z-i)/H,0,
                1+((1+f*h)*Z+l*i)/H])
    def face(mask):
        ids=[q for q in range(6) if mask>>q&1]
        x=s.zeros(6,1)
        values=(-M.extract(ids,ids)).inv()*(-M*s.ones(6,1)).extract(ids,[0])
        for q,val in zip(ids,values):x[q]=val
        return x
    B,D=face(27),face(57)
    GS,GC,GB,GD=map(growth,(S,C,B,D));checks=[]
    def eq(lhs,rhs,label):
        assert s.cancel(lhs-rhs)==0,label
        checks.append(label)
    for q in (0,1,2):eq(GS[q],0,f'generic source resident{q}')
    for q in (2,3,5):eq(GC[q],0,f'generic terminal resident{q}')
    for mask,xx,gg in ((27,B,GB),(57,D,GD)):
        for q in range(6):
            if mask>>q&1:eq(gg[q],0,f'fixed resident{mask}/{q}')
    EB=-GB[2];UA=-GS[5];VC=-GC[4];ID=-GD[1]
    eq(f*(1-S[3]),f*(1-B[3])+EB+S[2],'positive source3 complement')
    eq(f*i*(1-S[4]),f*i*(1-B[4])+(1+f*h)*S[2]+EB-f*GS[3],
       'positive source4 complement')
    eq(P*f*i*GS[4]-Q*EB,(f*i*j*a*e+Q*(1+f*h))*S[2]-Q*f*GS[3],
       'first comparison')
    eq((1+f*h)*(C[2]-S[2]),f*i*S[4]+g*C[5]-f*GS[3],'positive difference2')
    rem=1+k*(1-C[0])+l*(1-S[3])+w*(1-S[4])
    eq(k*(S[0]-C[0])-UA,rem,'positive compensated loss difference')
    eq(a*GC[1]-P*(S[0]-C[0]),b*S[4]+c*C[5]-GC[0]+a*e*(C[2]-S[2]),
       'cross growth difference')
    Nw=b*j*H+c*f*h*k+c*i*j*l+c*k+f*h+g*h*l+1+j*c*w*(1+f*h)
    eq(K*(j*c*l*h*GD[2]-L*VC),K*Nw*D[4]+j*a*K*H*C[1]-j*K*H*GC[0],
       'terminal comparison retains resident1')
    eq(Q*GB[5]-a*J*ID,(Q+c*J)*D[5],'fixed comparison')
    gap=L*J-f*i*j*c*l*h*k
    eq(gap,k*L+i*j*l*(1+f*h+c*k+g*h*l)+L*j*w,'positive final gap')
    assert all(c0>0 for c0 in s.Poly(gap,a,b,c,d,e,f,g,h,i,j,k,l,w).coeffs())
    # Independent normalized-block/mass product algebra.
    alpha,beta,gamma,eta=s.symbols('alpha beta gamma eta')
    ga,ua,eb,gb,gc,vc,gd,idx=s.symbols('ga ua eb gb gc vc gd idx')
    eq((alpha*ga)*(eta*gd)*(gamma*gc)*(beta*gb)
       -(gamma*vc)*(beta*eb)*(eta*idx)*(alpha*ua),
       alpha*beta*gamma*eta*(ga*gd*gc*gb-vc*eb*idx*ua),'mass cancellation')
    eq((P*f*i)*(a*k)*(j*c*l*h)*Q,P*a*Q*(f*i*j*c*l*h*k),'left comparison coefficient')
    eq(Q*P*L*a*J,P*a*Q*L*J,'right comparison coefficient')
    # These deliberately incorrect generic equations must be rejected.
    assert s.cancel(k*(S[0]-C[0])-UA-(rem+w*S[4]))!=0
    wrongC=C.copy();wrongC[2]-=i*g*l/H
    assert s.cancel(growth(wrongC)[2])!=0
    common=dict(status='PASS',findings=[],review_type='Independent written implication review and generic resident-solution identity audit.',
        exact_identities=len(checks),identity_labels=checks,negative_controls=2,
        reviewed_implications=['Positive GB/GD and saturated rows imply UA/EB>0.',
            'Source3/4 strict upper bounds follow from the two positive complement identities.',
            'Positive first gap gives GA>0, then VC>0 and C0<1.',
            'The retained w remainder is positive; no sign of C3-S3 is assumed.',
            'Positive cross gap gives GC>0, then ID>0.',
            'Terminal C1 may be positive and its nonnegative residual is retained.',
            'All multiplied rates and all block masses are strictly positive before cancellation.',
            'The explicit final positive polynomial contradicts the saturated product bound.',
            'Only selected faces need physicality; averaging uses their original positive masses.',
            'Source5 must vanish; no source39 application or whole-class permanence is certified.'],
        class_closure=False,seconds=round(time.monotonic()-started,3))
    for folder,name,count in [('zero-v','zero-s4-independent-review.json',129),
                               ('source-bounds','source-pool-independent-review.json',165)]:
        base=WORK/'algebra'/folder
        receipt=base/'verification.json';data=json.loads(receipt.read_text())
        assert data['status']=='PASS' and data['exact_identities']==count and data['class_closure'] is False
        for p,h0 in data['source_sha256'].items():assert sha(p)==h0,p
        paths=[Path(__file__),base/'PROOF.md',base/'verify.py',receipt,Path(s.__file__),Path(sys.executable)]
        record={**common,'proof_scope':data['scope'],
            'source_sha256':{str(p.resolve()):sha(p) for p in paths}}
        (HERE/name).write_text(json.dumps(record,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(status='PASS',identities=len(checks),reviews=2,seconds=round(time.monotonic()-started,3))))

if __name__=='__main__':main()
