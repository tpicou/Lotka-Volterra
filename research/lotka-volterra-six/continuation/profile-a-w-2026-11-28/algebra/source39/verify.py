"""Literal symbolic audit of the completed source23/39 w-only theorem.

No scanner, gate, previous proof implementation, or numerical search is used.
"""
from pathlib import Path
import hashlib
import json
import sys
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[5]
sys.path.insert(0, str(REPO / 'output/lv-tools'))
import sympy as s


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def audit():
    start = time.monotonic()
    a,b,c,d,e,f,g,h,i,j,k,l,w = variables = s.symbols('a b c d e f g h i j k l w')
    M = s.Matrix([[-1,a,0,0,-b,c],[-d,-1,e,0,0,0],
                  [0,0,-1,-f,0,g],[0,0,h,-1,i,0],
                  [j,0,0,0,-1,0],[-k,0,0,-l,-w,-1]])
    r = -M*s.ones(6,1)
    labels, positives, controls = [], [], []

    def eq(lhs, rhs, label):
        if s.cancel(lhs-rhs) != 0:
            raise AssertionError(label)
        labels.append(label)

    def pos(expr, label):
        poly = s.Poly(s.expand(expr), *variables)
        assert poly.terms() and all(value > 0 for value in poly.coeffs()), label
        positives.append(dict(label=label, terms=len(poly.terms())))

    def reject(lhs, rhs, label):
        difference = s.cancel(lhs-rhs)
        assert difference != 0, label
        controls.append(dict(label=label, status='REJECTED', difference=str(difference)))

    P=1+a*d; Q=P+b*j; K=1+c*k; H=1+f*h+g*h*l
    L=K*(1+f*h)+g*h*l; Jw=k+i*j*l+j*w
    N=b*j*H+c*f*h*k+c*i*j*l+c*k+f*h+g*h*l+1
    Nw=N+j*c*w*(1+f*h)
    DE=P+k*(a*e*g+c)
    expected={23:Q,39:DE,27:Q,44:H,45:L,46:H,57:1+b*j+c*Jw}
    faces={}; encoded={}
    for mask, want in expected.items():
        live=[index for index in range(6) if mask>>index&1]
        principal=-M.extract(live,live); rhs=r.extract(live,[0])
        determinant=s.expand(principal.det())
        eq(determinant,want,f'determinant/{mask}')
        pos(determinant,f'determinant/{mask}')
        inverse=principal.inv()*rhs
        numerators=[s.Integer(0)]*6
        for col,index in enumerate(live):
            replaced=principal.copy(); replaced[:,col]=rhs
            numerators[index]=s.expand(replaced.det())
            eq(numerators[index],determinant*inverse[col],f'inverse_vs_Cramer/{mask}/{index}')
        growth=[s.expand(r[index]*determinant+sum(M[index,z]*numerators[z] for z in range(6)))
                for index in range(6)]
        for index in live:
            eq(growth[index],0,f'resident/{mask}/{index}')
        faces[mask]=(s.Matrix(numerators)/determinant,s.Matrix(growth)/determinant)
        encoded[str(mask)]=dict(determinant=str(determinant),
            population_numerators=list(map(str,numerators)), growth_numerators=list(map(str,growth)))
    B,GB=faces[27]; D,GD=faces[57]; p=(a*e+c)/Q
    eq(B[0],1-p,'B/population0'); eq(B[4],1-j*p,'B/population4')
    eq(B[3],1-h-i*j*p,'B/population3')
    eq(GB[5],1+(k+j*w)*p+l*(1-B[3]),'B/positive_gain5')
    eq((1+b*j+c*Jw)*GD[2],Nw+a*(f*i*j+g*Jw),'D/positive_gain2_numerator')
    pos(Nw+a*(f*i*j+g*Jw),'D/positive_gain2_numerator')
    pos(Nw,'terminal/Nw'); pos(f*i*j*a*e+Q*(1+f*h),'source/positive_population2_coefficient')
    q2=1+f-g
    eq(faces[23][0][2],q2,'selected_A23/physical_q2')
    pos(f*i*j*(a*e*g+c)+Q*f*h*g,'source/positive_species5_coefficient')
    for mask in (23,39):
        A,GA=faces[mask]
        eq(A[3],0,f'source/{mask}/absent3')
        eq(A[2],q2+g*A[5],f'source/{mask}/population2_with_species5')
        EB=-GB[2]
        eq(GA[3],h*A[2]+B[3]+i*(A[4]-B[4]),f'source/{mask}/population4_upper_bound')
        eq(P*f*i*GA[4]-Q*EB,
           (f*i*j*a*e+Q*(1+f*h))*q2
           +(f*i*j*(a*e*g+c)+Q*f*h*g)*A[5]-Q*f*GA[3],f'source/{mask}/first_strict_gap')
        for terminal in (44,45,46):
            C,GC=faces[terminal]; T=A[0]-C[0]; X=C[2]-A[2]
            R=C[3]; Z=C[5]-A[5]; V=A[4]; UA=-GA[5]
            eq(X,-f*R+g*Z,f'cross/{mask}/{terminal}/row2')
            eq(h*X,R+i*V-GA[3],f'cross/{mask}/{terminal}/positive_X')
            eq(g*Z,X+f*R,f'cross/{mask}/{terminal}/positive_Z')
            eq(h*g*Z,(1+f*h)*R+i*V-GA[3],f'cross/{mask}/{terminal}/combined_rows23')
            eq(UA,k*T-l*R+w*V-Z,f'cross/{mask}/{terminal}/loss5_retains_w_and_source5')
            eq(h*g*(l*R+Z-w*V),H*R+(i-h*g*w)*V-GA[3],f'cross/{mask}/{terminal}/intermediate_remainder')
            eq(H*R,H+h*g*(k*(1-C[0])+w)-i,f'cross/{mask}/{terminal}/terminal_population3')
            rem=(1-V)*H*R+V*(H+h*g*k*(1-C[0]))-GA[3]
            eq(h*g*(l*R+Z-w*V),rem,f'cross/{mask}/{terminal}/positive_convex_remainder')
            eq(a*GC[1],P*T+b*V+c*Z-GC[0]+a*e*X,f'cross/{mask}/{terminal}/growth1')
            eq(h*g*(a*k*GC[1]-P*UA),
               h*g*k*(b*V+c*Z-GC[0]+a*e*X)+P*rem,f'cross/{mask}/{terminal}/strict_gap')
    for terminal in (44,45,46):
        C,GC=faces[terminal]; t=D[0]-C[0]; X=C[2]; W=D[4]; Y=C[1]; Ec=GC[0]
        eq(Ec,K*t+a*Y-c*l*h*X+(b+c*(l*i+w))*W,f'terminal/{terminal}/row0')
        eq(GD[2],H*X-(i*(f+g*l)+g*w)*W-g*k*t,f'terminal/{terminal}/row2')
        eq(-GC[4],j*t-W,f'terminal/{terminal}/row4')
        eq(K*(j*c*l*h*GD[2]-L*(-GC[4])),
           K*Nw*W+j*a*K*H*Y-j*K*H*Ec,f'terminal/{terminal}/strict_gap')
    t=D[0]-B[0]; z=D[5]; ID=-GD[1]
    eq(GB[5],Jw*t+z,'fixed/gain5'); eq(ID,d*t-B[1],'fixed/loss1')
    eq(a*ID,Q*t-c*z,'fixed/row01')
    eq(Q*GB[5]-a*Jw*ID,(Q+c*Jw)*z,'fixed/strict_gap')
    final_gap=L*Jw-f*i*j*c*l*h*k
    eq(final_gap,k*L+i*j*l*(1+f*h+c*k+g*h*l)+L*j*w,'product/positive_final_decomposition')
    pos(final_gap,'product/final_gap')
    # Every displayed identity is affine in C, so checking all three endpoint
    # faces authenticates the same identity for the original terminal average.
    C,GC=faces[44]; W=D[4]
    reject(K*(j*c*l*h*GD[2]-L*(-GC[4])),
           K*N*W+j*a*K*H*C[1]-j*K*H*GC[0],'negative_control/omit_w_terminal_correction')
    C,GC=faces[46]
    reject(K*(j*c*l*h*GD[2]-L*(-GC[4])),
           K*Nw*W-j*K*H*GC[0],'negative_control/omit_terminal_resident1')
    reject(final_gap,k*L+i*j*l*(1+f*h+c*k+g*h*l),'negative_control/omit_w_product_remainder')
    A,GA=faces[39]; C,GC=faces[44]
    reject(h*g*(l*C[3]+C[5]-A[5]-w*A[4]),
           (1-A[4])*H*C[3]+A[4]*(H+h*g*k*(1-C[0])),
           'negative_control/discard_source_row3_residual')
    families=[]
    for terminals in range(1,8):
        families.append(sorted([23,39,27,57]
            +[face for bit,face in enumerate((44,45,46)) if terminals>>bit&1]))
    assert len({tuple(family) for family in families})==7
    return dict(status='PASS',scope='Completed local saturation exclusion for both sources23/39 and nonempty terminal subset44/45/46, with fixed27/57; no class verdict.',
        displayed_families=families,
        exact_identities=len(labels),identity_labels=labels,positive_polynomial_certificates=positives,
        rejected_controls=controls,final_gap=str(s.expand(final_gap)),faces=encoded,
        class_closure=False,seconds=round(time.monotonic()-start,3))


if __name__ == '__main__':
    result=audit()
    inputs=[Path(__file__),HERE/'PROOF.md',Path(s.__file__),Path(sys.executable),
            HERE.parent/'e5-order/diagnostic.json']
    result['source_sha256']={str(path):sha(path) for path in inputs}
    result['python_version']=sys.version; result['sympy_version']=s.__version__
    path=HERE/'verification.json'
    path.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({key:result[key] for key in ('status','exact_identities','seconds')}))
