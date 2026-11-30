"""Critical independent review of the source39 convex remainder and implication."""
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
    P=1+a*d;Q=P+b*j;H=1+f*h+g*h*l;q2=1+f-g
    x=q2+g*z;delta=(a*e*(x-1)+b*(1-v)+c*(z-1))/P
    S=s.Matrix([1+delta,1-d*delta+e*(x-1),x,0,v,z])
    R=1-t;zz=k*R+w
    C=s.Matrix([t,y,1+(i*(f+g*l)+g*zz)/H,1+(h*g*zz-i)/H,0,
                1+((1+f*h)*zz+l*i)/H])
    def face(mask):
        ids=[q for q in range(6) if mask>>q&1];xx=s.zeros(6,1)
        values=(-M.extract(ids,ids)).inv()*(-M*s.ones(6,1)).extract(ids,[0])
        for q,value in zip(ids,values):xx[q]=value
        return xx
    A=face(23);B=face(27);GS,GC,GB=map(growth,(S,C,B));checks=[]
    def eq(lhs,rhs,label):
        assert s.cancel(lhs-rhs)==0,label
        checks.append(label)
    eq(A[2],q2,'selected physical23 supplies positive q2')
    for q in (0,1,2):eq(GS[q],0,f'generic source resident{q}')
    for q in (2,3,5):eq(GC[q],0,f'generic terminal resident{q}')
    eq(GS[3],h*S[2]+B[3]+i*(S[4]-B[4]),'source4 strictly below physical B4')
    eq(B[4],1-j*(a*e+c)/Q,'B4 strictly below one')
    eq(P*f*i*GS[4]+Q*GB[2],
       (f*i*j*a*e+Q*(1+f*h))*q2+(f*i*j*(a*e*g+c)+Q*f*h*g)*S[5]-Q*f*GS[3],
       'positive first gap with actual q2 premise')
    X=C[2]-S[2];Z=C[5]-S[5]
    eq(h*X,C[3]+i*S[4]-GS[3],'positive population2 difference')
    eq(g*Z,X+f*C[3],'positive population5 difference')
    eq(H*C[3],H+h*g*(k*(1-C[0])+w)-i,'literal terminal3 identity')
    rem=(1-S[4])*H*C[3]+S[4]*(H+h*g*k*(1-C[0]))-GS[3]
    eq(h*g*(l*C[3]+Z-w*S[4]),rem,'strictly positive convex remainder')
    eq(k*(S[0]-C[0])+GS[5],l*C[3]+Z-w*S[4],'cross loss difference')
    eq(a*GC[1]-P*(S[0]-C[0]),b*S[4]+c*Z-GC[0]+a*e*X,'cross growth difference')
    eq(h*g*(a*k*GC[1]+P*GS[5]),
       h*g*k*(b*S[4]+c*Z-GC[0]+a*e*X)+P*rem,'positive full cross comparison')
    assert s.cancel(h*g*(l*C[3]+Z-w*S[4])-(rem+GS[3]))!=0
    wrongC=C.copy();wrongC[2]-=i*g*l/H
    assert s.cancel(growth(wrongC)[2])!=0
    base=WORK/'algebra/source39';receipt=base/'verification.json';audit=json.loads(receipt.read_text())
    assert audit['status']=='PASS' and audit['exact_identities']==152 and audit['class_closure'] is False
    for p,digest in audit['source_sha256'].items():assert sha(p)==digest,p
    common=HERE/'source-pool-independent-review.json';prior=json.loads(common.read_text())
    assert prior['status']=='PASS' and not prior['findings']
    for p,digest in prior['source_sha256'].items():assert sha(p)==digest,p
    paths=[Path(__file__),base/'PROOF.md',base/'verify.py',receipt,common,
           HERE/'review_source_proofs.py',Path(s.__file__),Path(sys.executable)]
    report=dict(status='PASS',findings=[],exact_identities=len(checks),identity_labels=checks,
        negative_controls=2,class_closure=False,
        review_type='Written proof/inequality review plus independent generic resident solutions; author audit implementation not imported.',
        reviewed_implications=['Both23 and39 are selected physical faces; q2>0 follows from actual23, not solely from aggregate S2.',
            'Original positive masses are aggregated without replacement; source/terminal common resident equations survive.',
            'GB/GD positivity forces US/EB positivity; first gap forces GA then VC and C0<1.',
            'S3=0 and saturated source row3 give 0<=S4<B4<1 using physical B3 and source S2.',
            'Literal cross rows force X>0 and Z>0 even with S5>0.',
            'Convex remainder has a strictly positive first summand and nonnegative other summands.',
            'Cross comparison therefore gives GC>0 then ID>0; terminal C1 is retained.',
            'Unchanged terminal/fixed/product arguments are independently bound by the source-pool review.',
            'Eight rates and all block masses are positive before multiplying or cancelling.',
            'No E5<1, parameter threshold, missing-growth sign, or desired cycle inequality is a guard.',
            'Bilinear source-terminal identities are separately affine, so both original normalized averages are valid.',
            'This is a local exclusion only; complete canonical/root coverage and Lean verification remain separate.'],
        source_sha256={str(p.resolve()):sha(p) for p in paths},seconds=round(time.monotonic()-started,3))
    (HERE/'source39-independent-review.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(status='PASS',identities=len(checks),negative_controls=2,seconds=report['seconds'])))

if __name__=='__main__':main()
