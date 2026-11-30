"""Exact local u/v audit, independent of all scanner/coverage code."""
from pathlib import Path
from functools import lru_cache
import hashlib
import json
import sys
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[4]
sys.path.insert(0, str(REPO / 'output/lv-tools'))
import sympy as sp

sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
SUPPORTS = (7,15,23,27,44,45,46,57)


def require(ok, message):
    if not ok:
        raise ValueError(message)


@lru_cache(maxsize=1)
def audit():
    started = time.monotonic()
    labels = []; positive = []
    a,b,c,d,e,f,g,h,i,j,k,l,u,v = variables = sp.symbols('a b c d e f g h i j k l u v')

    def eq(lhs, rhs, label):
        require(sp.cancel(lhs-rhs) == 0, label)
        labels.append(label)

    def pos(poly, label):
        p = sp.Poly(sp.expand(poly), *variables)
        require(all(z.is_Integer and z > 0 for z in p.coeffs()), 'Nonpositive coefficient: ' + label)
        require(any(m[-2:] == (0,0) for m in p.monoms()), 'Strictness requires an optional input positive: ' + label)
        positive.append(dict(label=label, terms=len(p.terms())))

    M = sp.Matrix([[-1,a,u,0,-b,c],[-d,-1,e,0,0,v],[0,0,-1,-f,0,g],
                   [0,0,h,-1,i,0],[j,0,0,0,-1,0],[-k,0,0,-l,0,-1]])
    r = -M*sp.ones(6,1)
    P=1+a*d;Q=P+b*j;K=1+c*k;H=1+f*h+g*h*l
    L=K*(1+f*h)+g*h*l;J=k+i*j*l
    N=b*j*H+c*f*h*k+c*i*j*l+c*k+f*h+g*h*l+1
    theta=c*l*h-u;Lu=L+g*k*u;Nu=N+u*(g*k+j*i*(f+g*l))
    den_expected={7:P,15:P*(1+f*h),23:Q,27:Q,44:H,45:Lu,46:H,57:1+b*j+c*J}
    faces={}; encoded={}
    for mask in SUPPORTS:
        live=[s for s in range(6) if mask>>s&1]
        A=-M.extract(live,live);rhs=r.extract(live,[0])
        den=sp.expand(A.det());eq(den,den_expected[mask],f'determinant/{mask}');pos(den,f'determinant/{mask}')
        direct=A.inv()*rhs
        nums=[sp.Integer(0)]*6
        for col,s in enumerate(live):
            replaced=A.copy();replaced[:,col]=rhs
            nums[s]=sp.expand(replaced.det())
            eq(nums[s],den*direct[col],f'independent_inverse_vs_Cramer/{mask}/{s}')
        growth=[sp.expand(r[s]*den+sum(M[s,t]*nums[t] for t in range(6))) for s in range(6)]
        for s in live:eq(growth[s],0,f'actual_resident_equation/{mask}/{s}')
        faces[mask]=(den,nums,growth)
        encoded[str(mask)]=dict(residents=live,determinant=str(den),
            population_numerators=list(map(str,nums)),growth_numerators=list(map(str,growth)))
    den,x,G=faces[27];pn=a*e+a*v+c+u
    eq(x[0],den-pn,'B/x0');eq(x[4],den-j*pn,'B/x4');eq(x[3],(1-h)*den-i*j*pn,'B/x3')
    eq(G[5],den+k*pn+l*(den-x[3]),'B/positive_growth5')
    pos(den+k*pn+l*(h*den+i*j*pn),'B/growth5_positive_numerator')
    den,x,G=faces[57]
    eq(G[2],N+(a+u)*(f*i*j+g*J),'D/positive_growth2')
    pos(N+(a+u)*(f*i*j+g*J),'D/growth2_positive_numerator')
    F=1+h*(f-g)-i
    for mask in (7,23):
        den,x,G=faces[mask];eq(G[3],F*den+i*x[4],f'source_row3/{mask}')
    den,x,G=faces[15];eq((1+f*h)*x[3],F*den,'source15/population3')
    eq(Lu*(K+j*(b+c*l*i))+j*theta*(-f*i*K+g*(k*b-l*i)),K*Nu,'terminal_determinant_identity')
    eq(Lu+g*k*theta,K*H,'terminal_remainder_positive_identity')
    eq(Lu*J-f*i*j*theta*k,k*L+i*j*l*(1+f*h+c*k+g*h*l)+u*(g*k*J+f*i*j*k),'four_ratio_gap')
    for expr,label in ((Lu,'Lu'),(Nu,'Nu'),(K*H,'KH'),(K+j*(b+c*l*i),'terminal_W_loss'),
            (f*i*j*(a*e+u)+Q*(1+f*h),'source_X_gain'),(Q+(c+a*v)*J,'fixed_face_gap_coefficient'),
            (Lu*J-f*i*j*theta*k,'final_gap')):pos(expr,label)

    # Polynomial combinations of literal resident-row differences. No sign
    # assumption is hidden in these equalities; signs are established in PROOF.
    T,V,X,R,GA,EB,G3,Z,GC,UA,E,Y,VC,GD,W,GB,ID,b1=sp.symbols('T V X R GA EB G3 Z GC UA E Y VC GD W GB ID b1')
    r0=P*T-(a*e+u)*X-b*V;r4=GA-j*T-V;r2=EB-f*R+X;r3=G3-h*X-R+i*V
    eq(P*f*i*GA-Q*EB-(f*i*j*(a*e+u)+Q*(1+f*h))*X+Q*f*G3,
       f*i*j*r0+P*f*i*r4-Q*r2+Q*f*r3,'source/compensated')
    r2=X+f*R-g*Z;r3=R-h*X+i*V-G3
    eq((1+f*h)*X-g*Z-f*i*V+f*G3,r2-f*r3,'cross/positive_X')
    eq((1+f*h)*R-h*g*Z+i*V-G3,h*r2+r3,'cross/positive_R_source15')
    r0=T-a*Y+b*V+c*Z+u*X-E;r1=GC-d*T-Y-e*X-v*Z
    eq(a*GC-P*T-b*V-(c+a*v)*Z+E-(a*e+u)*X,a*r1-r0,'cross/growth1')
    eq(k*T-UA,l*R+Z+(k*T-l*R-Z-UA),'cross/growth5')
    # Here T=D0-C0, unlike the A0-C0 used in the preceding block.
    t0=E-K*T-a*Y+theta*X-(b+c*l*i)*W
    t4=VC-j*T+W;t2=GD-H*X+i*(f+g*l)*W+g*k*T
    tv=K*VC-j*theta*X+(K+j*(b+c*l*i))*W+j*a*Y-j*E
    tg=K*GD-Lu*X-(-f*i*K+g*(k*b-l*i))*W-g*k*a*Y+g*k*E
    eq(tv,K*t4-j*t0,'terminal/eliminate_growth4')
    eq(tg,K*t2+g*k*t0,'terminal/eliminate_growth2')
    eq(K*(j*theta*GD-Lu*VC)-K*Nu*W-j*a*K*H*Y+j*K*H*E,
       j*theta*tg-Lu*tv,'terminal/compensated')
    z0=c*Z-a*b1-(1+b*j)*T;z1=ID-d*T+b1+v*Z;z5=GB-J*T-Z
    eq(a*ID-Q*T+(c+a*v)*Z,a*z1+z0,'fixed_faces/row1')
    eq(Q*GB-a*J*ID-(Q+(c+a*v)*J)*Z,Q*z5-J*(a*z1+z0),'fixed_faces/strict_comparison')

    # Bind the residual abstractions to every actual source/terminal pair.
    point=lambda mask: [sp.cancel(v/faces[mask][0]) for v in faces[mask][1]]
    rate=lambda mask: [sp.cancel(v/faces[mask][0]) for v in faces[mask][2]]
    bx=point(27);bg=rate(27);dx=point(57);dg=rate(57)
    for s in (7,15,23):
        ax=point(s);ag=rate(s)
        eq(P*(ax[0]-bx[0]),(a*e+u)*ax[2]+b*(bx[4]-ax[4]),f'actual_source_difference/{s}')
        for t in (44,45,46):
            cx=point(t);cg=rate(t)
            eq(a*cg[1],P*(ax[0]-cx[0])+b*ax[4]+(c+a*v)*cx[5]-cg[0]+(a*e+u)*(cx[2]-ax[2]),f'actual_cross_row01/{s}/{t}')
            eq(-ag[5],k*(ax[0]-cx[0])-l*(cx[3]-ax[3])-cx[5],f'actual_cross_row5/{s}/{t}')
    for t in (44,45,46):
        cx=point(t);cg=rate(t)
        eq(K*(-cg[4]),j*theta*cx[2]-(K+j*(b+c*l*i))*dx[4]-j*a*cx[1]+j*cg[0],f'actual_terminal_growth4/{t}')
        eq(K*dg[2],Lu*cx[2]+(-f*i*K+g*(k*b-l*i))*dx[4]+g*k*a*cx[1]-g*k*cg[0],f'actual_terminal_growth2/{t}')
    eq(Q*bg[5]-a*J*(-dg[1]),(Q+(c+a*v)*J)*dx[5],'actual_fixed_face_comparison')
    bads=[(faces[45][0],L,'drop_u_in_terminal_denominator'),(Lu+g*k*theta,K*H+u,'corrupt_compensation'),
          (faces[57][2][2],N+a*(f*i*j+g*J),'drop_u_in_D_growth')]
    for left,right,label in bads:
        require(sp.cancel(left-right)!=0,'Malformed identity not detected: '+label)
    return dict(status='PASS',scope=__doc__,coefficients='a,...,l>0; u,v>=0; w=0',
                additional_invasion_guards=[],theta='Derived positive from saturation and physical terminals',
                displayed_sources=[7,15,23],displayed_fixed=[27,57],displayed_terminals=[44,45,46],local_families=49,
                exact_identities=len(labels),identity_labels=labels,positive_polynomials=positive,
                malformed_identity_controls=[x[2] for x in bads],faces=encoded,
                verification_seconds=round(time.monotonic()-started,2),
                source_sha256={str(Path(__file__).resolve()):sha(__file__),str(HERE/'PROOF.md'):sha(HERE/'PROOF.md'),str(HERE/'PROOF-UV.md'):sha(HERE/'PROOF-UV.md'),str(HERE/'verify_u.py'):sha(HERE/'verify_u.py'),str(HERE/'u-verification.json'):sha(HERE/'u-verification.json')},
                runtime=dict(python=sys.version,sympy=sp.__version__,sympy_module=str(Path(sp.__file__).resolve())),
                class_verdict='not assessed; full root coverage is separate')


if __name__=='__main__':
    target=HERE/'uv-verification.json'
    target.write_text(json.dumps(dict(status='RUNNING'))+'\n',encoding='utf-8')
    try:
        result=audit();target.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
        print(json.dumps({k:result[k] for k in ('status','exact_identities','local_families','verification_seconds')}),flush=True)
    except BaseException as exc:
        target.write_text(json.dumps(dict(status='FAIL',error_type=type(exc).__name__,error=str(exc)),indent=2)+'\n',encoding='utf-8')
        raise
