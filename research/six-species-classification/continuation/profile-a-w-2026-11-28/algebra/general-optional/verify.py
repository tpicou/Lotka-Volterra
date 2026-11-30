"""Literal audit for the old source pool and source23/39 with optional u/v/w.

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
    a,b,c,d,e,f,g,h,i,j,k,l,u,v,w = variables = s.symbols('a b c d e f g h i j k l u v w')
    M = s.Matrix([[-1,a,u,0,-b,c],[-d,-1,e,0,0,v],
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
        # Optional magnitudes may vanish. A positive base-only part witnesses
        # strictness for every positive a,...,l, even when u=v=w=0.
        base=s.Poly(s.expand(expr.subs({u:0,v:0,w:0})),a,b,c,d,e,f,g,h,i,j,k,l)
        assert base.terms() and all(value>0 for value in base.coeffs()), label
        positives.append(dict(label=label, terms=len(poly.terms()),base_terms=len(base.terms())))

    def reject(lhs, rhs, label):
        difference = s.cancel(lhs-rhs)
        assert difference != 0, label
        controls.append(dict(label=label, status='REJECTED', difference=str(difference)))

    P=1+a*d; Q=P+b*j; K=1+c*k; H=1+f*h+g*h*l
    L=K*(1+f*h)+g*h*l; Jw=k+i*j*l+j*w
    q=a*e+u; theta=c*l*h-u; Lu=L+g*k*u
    N=b*j*H+c*f*h*k+c*i*j*l+c*k+f*h+g*h*l+1
    Nuw=N+u*(g*k+j*i*(f+g*l))+j*w*(c*(1+f*h)+g*u)
    DE=P+k*(q*g+c+a*v)
    expected={7:P,15:P*(1+f*h),23:Q,39:DE,27:Q,44:H,45:Lu,46:H,57:1+b*j+c*Jw}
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
    B,GB=faces[27]; D,GD=faces[57]; p=(q+a*v+c)/Q
    eq(B[0],1-p,'B/population0'); eq(B[4],1-j*p,'B/population4')
    eq(B[3],1-h-i*j*p,'B/population3')
    eq(GB[5],1+(k+j*w)*p+l*(1-B[3]),'B/positive_gain5')
    eq((1+b*j+c*Jw)*GD[2],Nuw+a*(f*i*j+g*Jw),'D/positive_gain2_numerator')
    pos(Nuw+a*(f*i*j+g*Jw),'D/positive_gain2_numerator')
    pos(Nuw,'terminal/Nuw'); pos(Lu,'terminal/Lu')
    pos(f*i*j*q+Q*(1+f*h),'source/positive_population2_coefficient')
    for mask in (7,15,23):
        A,GA=faces[mask]
        eq(A[5],0,f'source/{mask}/absent5')
        EB=-GB[2]
        eq(EB,f*(B[3]-A[3])-A[2],f'source/{mask}/population3_upper_bound')
        eq(f*GA[3],(1+f*h)*A[2]+EB+f*i*(A[4]-B[4]),f'source/{mask}/population4_upper_bound')
        eq(P*f*i*GA[4]-Q*EB,
           (f*i*j*q+Q*(1+f*h))*A[2]-Q*f*GA[3],f'source/{mask}/first_strict_gap')
        for terminal in (44,45,46):
            C,GC=faces[terminal]; T=A[0]-C[0]; X=C[2]-A[2]
            R=C[3]-A[3]; Z=C[5]; UA=-GA[5]
            eq(X,-f*R+g*Z,f'cross/{mask}/{terminal}/row2')
            eq(R,h*X-i*A[4]+GA[3],f'cross/{mask}/{terminal}/row3')
            eq((1+f*h)*X,g*Z+f*i*A[4]-f*GA[3],f'cross/{mask}/{terminal}/positive_X')
            eq(UA,k*T-l*R+w*A[4]-Z,f'cross/{mask}/{terminal}/loss5_retains_w_term')
            eq(l*R+Z-w*A[4],1+k*(1-C[0])+l*(1-A[3])+w*(1-A[4]),f'cross/{mask}/{terminal}/positive_compensated_loss_remainder')
            eq(a*GC[1],P*T+b*A[4]+(c+a*v)*Z-GC[0]+q*X,f'cross/{mask}/{terminal}/growth1')
            eq(a*k*GC[1]-P*UA,
               k*(b*A[4]+(c+a*v)*Z-GC[0]+q*X)+P*(1+k*(1-C[0])+l*(1-A[3])+w*(1-A[4])),f'cross/{mask}/{terminal}/strict_gap')
    q2=1+f-g
    eq(faces[23][0][2],q2,'selected_A23/physical_q2')
    pos(f*i*j*(q*g+c+a*v)+Q*f*h*g,'source39/positive_species5_coefficient')
    for mask in (23,39):
        A,GA=faces[mask]
        eq(A[3],0,f'source39/{mask}/absent3')
        eq(A[2],q2+g*A[5],f'source39/{mask}/population2')
        eq(GA[3],h*A[2]+B[3]+i*(A[4]-B[4]),f'source39/{mask}/population4_bound')
        eq(P*f*i*GA[4]-Q*(-GB[2]),
           (f*i*j*q+Q*(1+f*h))*q2
           +(f*i*j*(q*g+c+a*v)+Q*f*h*g)*A[5]-Q*f*GA[3],f'source39/{mask}/first_strict_gap')
        for terminal in (44,45,46):
            C,GC=faces[terminal];T=A[0]-C[0];X=C[2]-A[2];R=C[3];Z=C[5]-A[5];V=A[4]
            eq(h*X,R+i*V-GA[3],f'source39_cross/{mask}/{terminal}/positive_X')
            eq(g*Z,X+f*R,f'source39_cross/{mask}/{terminal}/positive_Z')
            eq(H*R,H+h*g*(k*(1-C[0])+w)-i,f'source39_cross/{mask}/{terminal}/terminal_population3')
            rem=(1-V)*H*R+V*(H+h*g*k*(1-C[0]))-GA[3]
            eq(h*g*(l*R+Z-w*V),rem,f'source39_cross/{mask}/{terminal}/convex_remainder')
            eq(-GA[5],k*T-l*R+w*V-Z,f'source39_cross/{mask}/{terminal}/loss5')
            eq(a*GC[1],P*T+b*V+(c+a*v)*Z-GC[0]+q*X,f'source39_cross/{mask}/{terminal}/growth1')
            eq(h*g*(a*k*GC[1]+P*GA[5]),
               h*g*k*(b*V+(c+a*v)*Z-GC[0]+q*X)+P*rem,f'source39_cross/{mask}/{terminal}/strict_gap')
    for terminal in (44,45,46):
        C,GC=faces[terminal]; t=D[0]-C[0]; X=C[2]; W=D[4]; Y=C[1]; Ec=GC[0]
        eq(Ec,K*t+a*Y-theta*X+(b+c*(l*i+w))*W,f'terminal/{terminal}/row0')
        eq(GD[2],H*X-(i*(f+g*l)+g*w)*W-g*k*t,f'terminal/{terminal}/row2')
        eq(-GC[4],j*t-W,f'terminal/{terminal}/row4')
        eq(K*(j*theta*GD[2]-Lu*(-GC[4])),
           K*Nuw*W+j*a*K*H*Y-j*K*H*Ec,f'terminal/{terminal}/strict_gap_derives_theta')
    t=D[0]-B[0]; z=D[5]; ID=-GD[1]
    eq(GB[5],Jw*t+z,'fixed/gain5'); eq(ID,d*t-B[1]-v*z,'fixed/loss1')
    eq(a*ID,Q*t-(c+a*v)*z,'fixed/row01')
    eq(Q*GB[5]-a*Jw*ID,(Q+(c+a*v)*Jw)*z,'fixed/strict_gap')
    final_gap=Lu*Jw-f*i*j*theta*k
    eq(final_gap,k*L+i*j*l*(1+f*h+c*k+g*h*l)+L*j*w+u*k*(g*Jw+f*i*j),'product/positive_final_decomposition')
    pos(final_gap,'product/final_gap')
    # Every displayed identity is affine in C, so checking all three endpoint
    # faces authenticates the same identity for the original terminal average.
    C,GC=faces[44]; W=D[4]
    reject(K*(j*theta*GD[2]-Lu*(-GC[4])),
           K*N*W+j*a*K*H*C[1]-j*K*H*GC[0],'negative_control/omit_w_terminal_correction')
    C,GC=faces[46]
    reject(K*(j*theta*GD[2]-Lu*(-GC[4])),
           K*Nuw*W-j*K*H*GC[0],'negative_control/omit_terminal_resident1')
    reject(final_gap,k*L+i*j*l*(1+f*h+c*k+g*h*l),'negative_control/omit_w_product_remainder')
    A,GA=faces[23]; C,GC=faces[44]
    reject(-GA[5],k*(A[0]-C[0])-l*(C[3]-A[3])-C[5],'negative_control/discard_source23_w_term')
    families=[]
    for sources in range(1,8):
        for terminals in range(1,8):
            families.append(sorted([27,57]+[face for bit,face in enumerate((7,15,23)) if sources>>bit&1]
                +[face for bit,face in enumerate((44,45,46)) if terminals>>bit&1]))
    assert len({tuple(family) for family in families})==49
    for terminals in range(1,8):
        families.append(sorted([23,39,27,57]+[face for bit,face in enumerate((44,45,46)) if terminals>>bit&1]))
    assert len({tuple(family) for family in families})==56
    return dict(status='PASS',scope='Two local saturation exclusions for positive base magnitudes and optional u,v,w>=0: source pool7/15/23 or source pair23/39, terminal subsets44/45/46, fixed27/57; no class verdict.',
        displayed_families=families,
        exact_identities=len(labels),identity_labels=labels,positive_polynomial_certificates=positives,
        rejected_controls=controls,final_gap=str(s.expand(final_gap)),faces=encoded,
        class_closure=False,seconds=round(time.monotonic()-start,3))


if __name__ == '__main__':
    result=audit()
    inputs=[Path(__file__),HERE/'PROOF.md',Path(s.__file__),Path(sys.executable)]
    result['source_sha256']={str(path):sha(path) for path in inputs}
    result['python_version']=sys.version; result['sympy_version']=s.__version__
    path=HERE/'verification.json'
    path.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({key:result[key] for key in ('status','exact_identities','seconds')}))
