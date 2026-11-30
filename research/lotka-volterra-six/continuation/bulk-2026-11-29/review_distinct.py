"""Independent SymPy reconstruction of the distinct optional-input transfer."""
from pathlib import Path
import hashlib, json, sys, time
HERE=Path(__file__).resolve().parent
PUBLIC=HERE.parents[1]
sys.path[:0]=[str(PUBLIC.parents[1]/'output/lv-tools'),str(HERE)]
import sympy as s
import local_gate

def run():
    started=time.monotonic()
    a,b,c,d,e,f,g,h,i,j,k,l=s.symbols('a b c d e f g h i j k l',positive=True)
    m,n,t=s.symbols('m n t',nonnegative=True)
    B=s.Matrix([[-1,a,0,t,n,-b],[0,-1,0,0,c,0],[0,m,-1,0,d,e],
                [0,0,-f,-1,0,-g],[0,-h,-i,j,-1,0],[k,0,0,l,0,-1]])
    old=B.subs({m:0,n:0,t:0},simultaneous=True).subs({a:a+n+t,d:d+m},simultaneous=True)
    def face(mat,mask):
        ids=[z for z in range(6) if mask>>z&1];r=-mat*s.ones(6,1)
        block=mat.extract(ids,ids);live=block.inv()*(-r.extract(ids,[0]))
        x=s.zeros(6,1)
        for idx,val in zip(ids,live):x[idx]=s.factor(val)
        return x,(r+mat*x).applyfunc(s.factor),s.factor((-block).det())
    new={mask:face(B,mask) for mask in (26,28,37,44,51)}
    prior={mask:face(old,mask) for mask in (28,37,44)}
    labels=[]
    def eq(label,lhs,rhs=0):
        if s.cancel(lhs-rhs)!=0:raise ValueError(label)
        labels.append(label)
    Q=1+c*h;P=1+b*k;S=i+j*(f+g);q=i-j;K=i+f*j
    for mask,(x,G,den) in new.items():
        for idx in range(6):
            if mask>>idx&1:eq(f'resident {mask}/{idx}',G[idx])
        if any(coef<=0 for coef in s.Poly(den,a,b,c,d,e,f,g,h,i,j,k,l,m,n,t).coeffs()):
            raise ValueError('Denominator positivity')
    for idx in range(6):eq('C old equality '+str(idx),new[37][1][idx],prior[37][1][idx])
    for idx in (2,3,4,5):eq('D unchanged growth '+str(idx),new[44][1][idx],prior[44][1][idx])
    eq('D old loss bounds actual',new[44][1][0]-prior[44][1][0],t*new[44][0][3])
    eq('A source strict remainder',new[26][1][0]-(1+b),(a*c+n)*S/Q+t*(f+g))
    eq('A loss strict remainder',(e-1)+new[26][1][2],(d+c*m)*S/Q)
    eq('E3 forces positive q',-P*Q*new[51][1][3],
       g*k*(a*c+n)*q-Q*(P*(1+f)+g*(l+k*t)))
    eq('E/A source ratio',g*new[51][1][2]+e*new[51][1][3],
       g+g*(d+c*m)*q/Q+e*(1+f))
    eq('C physical parameter domain',P*new[37][0][2],(1-d-m)*P-e*((a+n+t)*k+l))
    eq('B actual loss vs formal loss',new[28][1][5]-prior[28][1][5],
       l*f*m*(1+h+g*j+(d+m+e)*K)/((1+d*K)*(1+(d+m)*K)))
    v0=1-k+l*(g+e*f);zeta=k-1-l*g;w=(1+f)*(k-1)-l*g
    eq('Retained B5 necessary cone',-(1+d*K)*new[28][1][5],
       -v0+d*(zeta*q+w*j+l*f*h)-l*f*m)
    eq('Source v0 strictness',v0,new[26][1][5]+l*f*(e-1))
    # The final strict-gap comparison uses actual C,D, not formal physicality.
    actual=e*(1+b)*new[37][1][3]*new[44][1][4]-g*(e-1)*new[37][1][4]*new[44][1][0]
    formal=e*(1+b)*prior[37][1][3]*prior[44][1][4]-g*(e-1)*prior[37][1][4]*prior[44][1][0]
    eq('Actual strict gap strengthens inherited gap',actual-formal,
       -g*(e-1)*new[37][1][4]*t*new[44][0][3])
    files=[Path(__file__),HERE/'distinct/PROOF.md',HERE/'distinct/local_certificate.py',
           PUBLIC/'distinct_certificate.py',HERE/'local_gate.py']
    report=dict(status='PASS',scope=__doc__,exact_checks=len(labels),labels=labels,
        mathematical_review={
          'forced_signs':'Rows 0,2,3,4,5 force strict losses; row1 forces c>1.',
          'coefficient_domain':'Actual C gives 0<d+m<1; actual B5 yields the inherited low-regime bound.',
          'formal_physicality':'No formal B or D physicality assumed; only actual population equations and explicit loss bounds.',
          'strictness':'Positive base terms and actual strict guards cover m,n,t=0.',
          'conclusion':'Local five-selected-support exclusion only; root coverage remains separate.'},
        source_sha256={str(p):hashlib.sha256(p.read_bytes()).hexdigest() for p in files},
        python=sys.version,sympy=s.__version__,seconds=round(time.monotonic()-started,3))
    (HERE/'distinct/independent-review.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:report[k] for k in ('status','exact_checks','seconds')}))

if __name__=='__main__':run()
