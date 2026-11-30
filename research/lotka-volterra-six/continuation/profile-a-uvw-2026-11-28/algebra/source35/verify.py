"""Exact source35 exclusion audit; no coverage, previous proof or solver imports."""
from pathlib import Path
import hashlib,itertools,json,sys,time
HERE=Path(__file__).resolve().parent;REPO=HERE.parents[5]
sys.path.insert(0,str(REPO/'output/lv-tools'))
import sympy as s
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()

def audit():
    started=time.monotonic()
    a,b,c,d,e,f,g,h,i,j,k,l,u,v,w=variables=s.symbols('a b c d e f g h i j k l u v w')
    M=s.Matrix([[-1,a,u,0,-b,c],[-d,-1,e,0,0,v],[0,0,-1,-f,0,g],
        [0,0,h,-1,i,0],[j,0,0,0,-1,0],[-k,0,0,-l,-w,-1]])
    r=-M*s.ones(6,1);growth=lambda x:r+M*x
    ids=[];positives=[];controls=[]
    def eq(lhs,rhs,label):
        assert s.cancel(lhs-rhs)==0,label
        ids.append(label)
    def positive(expr,label):
        chambers=[]
        for bits in itertools.product((0,1),repeat=3):
            p=s.Poly(s.expand(expr.subs({x:0 for x,bit in zip((u,v,w),bits) if not bit})),*variables)
            assert not p.is_zero and all(z>0 for z in p.coeffs()),(label,bits)
            chambers.append(len(p.terms()))
        positives.append(dict(label=label,optional_zero_chamber_terms=chambers))
    def reject(lhs,rhs,label):
        residual=s.cancel(lhs-rhs);assert residual!=0,label
        controls.append(dict(label=label,status='REJECTED',residual=str(residual)))
    P=1+a*d;Q=P+b*j;q=a*e+u;H=1+f*h+g*h*l;Jw=k+i*j*l+j*w
    N=b*j*H+c*f*h*k+c*i*j*l+c*k+f*h+g*h*l+1
    Nuw=N+u*(g*k+j*i*(f+g*l))+j*w*(c*(1+f*h)+g*u)
    denD=1+b*j+c*Jw;numD=Nuw+a*(f*i*j+g*Jw)
    A0,A1,A5=s.symbols('A0 A1 A5')
    F0,F2,F3,F4,F5=s.symbols('F0 F2 F3 F4 F5')
    C1,C2,C3,C5=s.symbols('C1 C2 C3 C5')
    A=s.Matrix([A0,A1,0,0,0,A5]);F=s.Matrix([F0,0,F2,F3,F4,F5]);C=s.Matrix([0,C1,C2,C3,0,C5])
    gA,gF,gC=map(growth,(A,F,C))
    # Identity residuals record exactly which resident equations are used.
    eq(g*(F5-A5),gF[2]-gA[2]+F2+f*F3,'generic_fixed/row2_population_difference')
    eq(k*(A0-F0)-(F5-A5+l*F3+w*F4),gF[5]-gA[5],'generic_fixed/row5_resident_residual')
    eq(gF[1],gA[1]+d*(A0-F0)+A1+e*F2+v*(F5-A5),'generic_fixed/row1_growth_difference')
    eq(g*(C5-A5),C2+f*C3+gC[2]-gA[2],'generic_terminal/row2_population_difference')
    eq(a*gC[1],P*A0+q*C2+(c+a*v)*(C5-A5)-gC[0]+gA[0]+a*gA[1],'generic_terminal/combined01')
    # Direct literal systems for every possible selected face.
    expected={35:P+k*(c+a*v),44:H,46:H,53:1+b*j+(c+g*u)*(k+j*w),57:denD}
    faces={};encoded={}
    for mask,want in expected.items():
        live=[z for z in range(6) if mask>>z&1]
        principal=-M.extract(live,live);rhs=r.extract(live,[0]);det=s.expand(principal.det(method='berkowitz'))
        eq(det,want,f'face/{mask}/determinant');positive(det,f'face/{mask}/determinant')
        unknown=s.symbols('x0:'+str(len(live)))
        values=list(s.linsolve((principal,rhs),unknown));assert len(values)==1
        x=s.zeros(6,1)
        for z,value in zip(live,values[0]):x[z]=s.cancel(value)
        gx=growth(x).applyfunc(s.cancel);faces[mask]=(x,gx)
        numerators=[];rates=[]
        for z in range(6):
            numerator=s.cancel(det*x[z]);rate=s.cancel(det*gx[z])
            assert s.denom(numerator)==s.denom(rate)==1
            numerators.append(s.expand(numerator));rates.append(s.expand(rate))
            if z in live:eq(gx[z],0,f'face/{mask}/resident/{z}')
            else:eq(x[z],0,f'face/{mask}/absent/{z}')
        encoded[str(mask)]=dict(determinant=str(det),population_numerators=list(map(str,numerators)),growth_numerators=list(map(str,rates)))
    AA,GA=faces[35];DD,GD=faces[57];EE,GE=faces[53]
    eq(denD*GD[2],numD,'fixed57/strict_positive_growth2_numerator')
    positive(numD,'fixed57/strict_positive_growth2_numerator')
    for expression,label in ((P,'P'),(q,'q'),(c+a*v,'cross_coefficient5')):positive(expression,label)
    for mask in (57,53):
        FF,GF=faces[mask]
        eq(g*(FF[5]-AA[5]),GF[2]-GA[2]+FF[2]+f*FF[3],f'fixed/{mask}/population5_difference')
        eq(k*(AA[0]-FF[0]),FF[5]-AA[5]+l*FF[3]+w*FF[4],f'fixed/{mask}/population0_difference')
        eq(GF[1],d*(AA[0]-FF[0])+AA[1]+e*FF[2]+v*(FF[5]-AA[5]),f'fixed/{mask}/positive_growth1')
    for mask in (44,46):
        CC,GC=faces[mask]
        eq(g*(CC[5]-AA[5]),CC[2]+f*CC[3]-GA[2],f'terminal/{mask}/population5_difference')
        eq(a*GC[1],P*AA[0]+q*CC[2]+(c+a*v)*(CC[5]-AA[5])-GC[0],f'terminal/{mask}/positive_growth1')
    # The actual terminal mixture keeps its positive face weights; neither
    # a virtual terminal point nor a replacement mass is introduced.
    z=s.symbols('z');CC=z*faces[44][0]+(1-z)*faces[46][0];GC=growth(CC)
    for n in range(6):eq(GC[n],z*faces[44][1][n]+(1-z)*faces[46][1][n],f'terminal_average/affine_row/{n}')
    eq(g*(CC[5]-AA[5]),CC[2]+f*CC[3]-GA[2],'terminal_average/population5_difference')
    eq(a*GC[1],P*AA[0]+q*CC[2]+(c+a*v)*(CC[5]-AA[5])-GC[0],'terminal_average/positive_growth1')
    alpha,beta,gamma,eta=s.symbols('alpha beta gamma eta')
    total=alpha*GA+beta*GD+gamma*GC+eta*GE
    eq(total[0],gamma*GC[0],'saturated_rows/row0')
    eq(total[2],alpha*GA[2]+beta*GD[2],'saturated_rows/row2')
    eq(total[1],beta*GD[1]+gamma*GC[1]+eta*GE[1],'saturated_rows/row1')
    reject(gF[1],gA[1]+d*(A0-F0)+A1+v*(F5-A5),'negative/omit_fixed_population2')
    reject(k*(A0-F0)-(F5-A5+l*F3),gF[5]-gA[5],'negative/omit_optional_w')
    reject(a*gC[1],P*A0+a*e*C2+c*(C5-A5)-gC[0]+gA[0]+a*gA[1],'negative/omit_optional_u_v')
    reject(denD*GD[2],N+a*(f*i*j+g*Jw),'negative/omit_optional_fixed57_corrections')
    families=[sorted([35,57]+([53] if extra else [])+[face for bit,face in enumerate((44,46)) if terminal>>bit&1])
        for extra in (False,True) for terminal in range(1,4)]
    assert len(set(map(tuple,families)))==6
    return dict(status='PASS',class_closure=False,exact_identities=len(ids),identity_labels=ids,
        positive_polynomials=positives,rejected_controls=controls,displayed_families=families,faces=encoded,
        scope='Source35, mandatory fixed57, optional53, nonempty terminal subset44/46; twelve positive base parameters and nonnegative u/v/w; actual positive selected masses. No root or class verdict.',
        seconds=round(time.monotonic()-started,3))

if __name__=='__main__':
    out=HERE/'verification.json';out.write_text('{"status":"RUNNING"}\n',encoding='utf-8')
    paths=[Path(__file__),HERE/'PROOF.md',Path(sys.executable),Path(s.__file__)]
    before={str(p):sha(p) for p in paths}
    try:
        result=audit();assert all(sha(p)==h for p,h in before.items()),'Changed audit input'
        result['source_sha256']=before;result['python_version']=sys.version;result['sympy_version']=s.__version__
        out.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
        print(json.dumps({key:result[key] for key in ('status','exact_identities','seconds')}))
    except BaseException as exc:
        out.write_text(json.dumps(dict(status='FAIL',error=repr(exc),source_sha256=before),indent=2)+'\n',encoding='utf-8');raise
