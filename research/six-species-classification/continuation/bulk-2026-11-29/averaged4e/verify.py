"""Independent exact local algebra audit for the three-input averaged4e theorem.

No public certificate, solver, scanner, or existing local-proof implementation
is imported. This verifies local identities; root coverage remains separate.
"""
from pathlib import Path
import hashlib
import itertools
import json
import sys
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[4]
sys.path.insert(0, str(REPO / "output/lv-tools"))
import sympy as s


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def verify():
    started = time.monotonic()
    a,b,c,d,e,f,g,h,i,j,k,l,u,v,t = variables = s.symbols(
        "a b c d e f g h i j k l u v t")
    optional = (u,v,t)
    B = s.Matrix([[-1,0,a,0,u,-b],[0,-1,v,0,0,c],
                  [0,0,-1,-d,e,0],[0,f,g,-1,0,0],
                  [0,-h,0,-i,-1,-j],[k,0,t,0,l,-1]])
    rho = -B*s.ones(6,1)
    growth = lambda point: rho+B*point
    identities, positives, controls = [], [], []

    def eq(lhs, rhs, label):
        if __name__ == "__main__" and len(identities)%10==0:
            print(json.dumps({"checking":label,"checked":len(identities)}),flush=True)
        residual = s.cancel(lhs-rhs)
        if residual != 0:
            raise AssertionError((label, str(s.factor(residual))))
        identities.append(label)

    def pos(poly, label):
        poly = s.Poly(s.expand(poly), *variables)
        if poly.is_zero or any(coef <= 0 for coef in poly.coeffs()):
            raise AssertionError((label, "nonpositive coefficient"))
        chambers = []
        for bits in itertools.product((0,1), repeat=3):
            reduced = s.Poly(poly.as_expr().subs(
                {var:0 for var,bit in zip(optional,bits) if not bit}), *variables)
            if reduced.is_zero or any(coef <= 0 for coef in reduced.coeffs()):
                raise AssertionError((label, bits))
            chambers.append({"optional_bits":list(bits),"terms":len(reduced.terms())})
        positives.append({"label":label,"terms":len(poly.terms()),
                          "optional_zero_chambers":chambers})

    def reject(lhs, rhs, label):
        residual = s.cancel(lhs-rhs)
        if residual == 0:
            raise AssertionError((label, "false identity accepted"))
        controls.append({"label":label,"status":"REJECTED",
                         "residual":str(s.factor(residual))})

    D=1+b*k
    q=(k*a+t)/D
    p=(k*u+l)/D
    alpha=j/c
    r=v+c*q
    z=c*p
    T=h+alpha
    N=T+i*f
    J=c*N
    C=i*g+(h+i*f)*v
    R=q+p
    B0=1+C+J*R
    E=e-1-d*(g+f*(r+z))
    eq(B0,1+i*g-alpha*v+N*(r+z),"fixed43/B0_rearrangement")
    pos(D,"normalization/D")
    pos(s.expand(c*J),"fixed58/cJ")

    # Construct each literal resident system directly, independently of the
    # compact source/terminal formulas used elsewhere in this audit.
    faces, encoded = {}, {}
    face_masks=(28,29,37,39,43,45,53,58,60)
    for mask in face_masks:
        live=[index for index in range(6) if mask>>index&1]
        principal=-B.extract(live,live)
        rhs=rho.extract(live,[0])
        det=s.expand(principal.det(method="berkowitz"))
        pos(det,f"face/{mask}/positive_determinant")
        point=s.zeros(6,1)
        solution=list(s.linsolve((principal,rhs)))
        if len(solution)!=1:
            raise AssertionError((mask,"not uniquely solved"))
        for index,value in zip(live,solution[0]):
            point[index]=s.cancel(value)
        rates=growth(point).applyfunc(s.cancel)
        for index in range(6):
            if index in live:
                eq(rates[index],0,f"face/{mask}/resident/{index}")
            else:
                eq(point[index],0,f"face/{mask}/absent/{index}")
        # Bind every reconstructed coordinate and growth numerator to the
        # independent determinant; all are actual polynomial numerators.
        population_numerators=[s.cancel(det*x) for x in point]
        growth_numerators=[s.cancel(det*x) for x in rates]
        if any(s.denom(x)!=1 for x in population_numerators+growth_numerators):
            raise AssertionError((mask,"nonpolynomial numerator"))
        faces[mask]=(point,rates)
        encoded[str(mask)]={"determinant":str(det),
            "population_numerators":list(map(str,population_numerators)),
            "growth_numerators":list(map(str,growth_numerators))}

    f43,g43=faces[43]
    eq(f43[5],1-R,"fixed43/population5")
    eq(f43[1],1-r-z,"fixed43/population1")
    eq(f43[3],1-g-f*(r+z),"fixed43/population3")
    eq(g43[4],B0,"fixed43/growth4")
    eq(g43[2],-E,"fixed43/growth2")
    s58=(l*C-k-t)/(1+l*J)
    V58=(C+J*(k+t))/(1+l*J)
    K=1+d*(g+f*v)-d*c*f*s58+e*V58
    I=q+s58-p*V58
    f58,g58=faces[58]
    eq(f58[5],1+s58,"fixed58/population5")
    eq(f58[4],1+V58,"fixed58/population4")
    eq(g58[2],K,"fixed58/growth2")
    eq(-k*g58[0]/D,I,"fixed58/scaled_growth0")

    # Arbitrary physical source averages satisfy these exact equations.
    H,gamma,beta=s.symbols("H gamma beta")
    source_s=d*H+e*(beta-1)
    source_shift=q*source_s+p*(beta-1)
    source=s.Matrix([1+a*source_s+u*(beta-1)-b*source_shift,
                     gamma,1+source_s,1-H,beta,1+source_shift])
    source_rates=growth(source)
    GA=1+v*source_s+c*source_shift-gamma
    UA=j*source_shift-1-h-i*H+h*gamma+beta
    eq(source_rates[0],0,"source/general_resident0")
    eq(source_rates[2],0,"source/general_resident2")
    eq(source_rates[5],0,"source/general_resident5")
    eq(source_rates[1],GA,"source/general_growth1")
    eq(source_rates[4],-UA,"source/general_growth4")
    eq(source_rates[3],H-f+f*gamma+g*source_s,"source/general_growth3")
    eq((alpha*GA-UA).subs(beta,0),
       alpha+1+h+i*H-(alpha+h)*gamma+alpha*v*(d*H-e),
       "source/ordinary_ratio_gap")
    eq(d*(H+g*(d*H-e)),e+(1+d*g)*(d*H-e),
       "source/ordinary_df_bound")
    eq(1-faces[45][0][3],(f+e*g)/(1+d*g),"source45/positive_H")
    for mask in (37,39):
        eq(1-faces[mask][0][3],1,f"source{mask}/H_one")
        eq(faces[mask][0][2]-1,d-e,f"source{mask}/population2_shift")

    # Generic terminal identities, first with resident-equation residuals.
    X,y,V,w,Z0=s.symbols("X y V w Z0")
    terminal=s.Matrix([Z0,0,1+X,1+y,1+V,1-w])
    terminal_rates=growth(terminal)
    eq(terminal_rates[2],-X-d*y+e*V,"terminal/row2")
    eq(terminal_rates[3],-y+g*X-f,"terminal/row3")
    eq(terminal_rates[4],-V+h-i*y+j*w,"terminal/row4")
    M=c*w-v*X-1
    eq(terminal_rates[1],-M,"terminal/loss1")
    eq(terminal_rates[5],k*Z0+t*X+l*V+w-k,"terminal/retained_growth5")
    L0=q*X+p*V+w
    eq(k*terminal_rates[0]/D,L0-terminal_rates[5]/D,
       "terminal/retained_scaled_growth0")
    Delta=k-(t*X+l*V+w)
    eq(Delta,-terminal_rates[5]+k*Z0,"terminal/Delta")
    k0=t*(1+X)+l*V+w
    eq((k+t)-k0,Delta,"terminal/actual_kstar_gap")
    s0=(l*C-k0)/(1+l*J)
    V0=(C+J*k0)/(1+l*J)
    K0=1+d*(g+f*v)-d*c*f*s0+e*V0
    I0=q+s0-p*V0
    eq(K-K0,(d*c*f+e*J)*Delta/(1+l*J),"fixed58/K_comparison")
    eq(I-I0,-(1+p*J)*Delta/(1+l*J),"fixed58/I_comparison")

    # Solve the terminal resident relations independently in terms of w.
    Q=1+d*g+e*i*g
    terminal_V=((1+d*g)*(h+j*w)+i*f)/Q
    terminal_X=(d*f+e*(h+i*f+j*w))/Q
    terminal_y=g*terminal_X-f
    term_sub={X:terminal_X,V:terminal_V,y:terminal_y}
    for row in (2,3,4):
        eq(terminal_rates[row].subs(term_sub),0,f"terminal/solved_resident/{row}")
    eq(((1+d*g)*X).subs(term_sub),(d*f+e*V).subs(term_sub),
       "terminal/positive_X_identity")
    eq((Q*V).subs(term_sub),(1+d*g)*(h+j*w)+i*f,
       "terminal/positive_V_identity")
    Kconst=1+d*(g+f*v)+e*C+(d*c*f+e*J)*(w+t*(1+X))
    Khat=(1+X)*(N+d*(h+alpha)*g+d*alpha*f*v)+d*alpha*f*M
    Iconst=q-w-p*C-p*J*w-t*(1+X)*(1+p*J)
    Ihat=N*(r-z*V)+i*g-alpha*v-V
    Lhat=r*X+z*V+1+M
    eq(((1+l*J)*K0-Kconst-l*c*Khat).subs(term_sub),0,
       "endpoint/K_affine_decomposition")
    eq((1+l*J)*I0,Iconst+l*Ihat,"endpoint/I_affine_decomposition")
    eq(B0-Ihat,(1+V)*(1+N*z),"endpoint/B0_minus_Ihat")
    eq(c*L0,Lhat,"endpoint/Lhat")
    # The positive affine decomposition does not differentiate in l or
    # assume q,p independent: check its algebra at the same parameters.
    ga,ua,be,mm,bb,kc,kh,ic,ih,lh,cc,ll,jj=s.symbols(
        "ga ua be mm bb kc kh ic ih lh cc ll jj")
    difference=(1+ll*jj)*(ga*bb*((kc+ll*cc*kh)/(1+ll*jj))*(lh/cc)
                            -ua*be*((ic+ll*ih)/(1+ll*jj))*mm)
    desired=(ga*bb*kc*(lh/cc)-ua*be*ic*mm)+ll*(
        ga*bb*kh*lh-ua*be*ih*mm)
    eq(difference,desired,"endpoint/generic_full_gap_composition")

    # Source53 exact formulas and endpoint compensation.
    ss=d-e
    R0=r-v
    Ahat=r*ss-z
    G=1+Ahat
    U=alpha*(R0*ss-z)-1-h-i
    Hsrc=r*e+z
    Dsrc=1+alpha*(R0*e+z)
    beta53=-U/Dsrc
    P0=1+g*ss
    F=f-P0
    V39=(T*r-alpha*v)*ss-T*z-1-i
    eq(faces[53][0][4],beta53,"source53/actual_population4")
    eq(faces[53][1][1],G+Hsrc*beta53,"source53/actual_growth1")
    eq(faces[37][1][1],G,"source37/actual_growth1")
    eq(faces[37][1][4],-U,"source37/actual_growth4")
    eq(faces[39][1][4],-V39,"source39/actual_growth4")
    eq(T*r-alpha*v,h*v+T*c*q,"source39/positive_s_coefficient")
    eq(faces[39][1][3],1+f*Ahat+g*ss,"source39/actual_growth3")
    eq(faces[37][1][3],-F,"source37/actual_growth3")
    eq(faces[53][1][3],-F+g*e*beta53,"source53/actual_growth3")
    eq(GA.subs(H,1),G+Hsrc*beta-gamma,"source53/mean_growth1")
    eq(UA.subs(H,1),U+h*gamma+Dsrc*beta,"source53/mean_loss4")
    eq(source_rates[3].subs(H,1),-F+f*gamma+g*e*beta,
       "source53/mean_growth3")
    Vbar=(N+d*g*T)/Q
    ybar=(e*g*T-f)/Q
    eq(Vbar,T-i*ybar,"source53/barred_relation")
    eq(terminal_V,Vbar+alpha*(1+d*g)*(c*w-1)/Q,
       "source53/terminal_above_barred")
    eq(Q*(1+ybar),e*g*(1+i+T)-F,"source53/strict_F_bound")
    Ibar=N*r+i*g-alpha*v-(1+N*z)*Vbar
    eq(Ibar-Ihat,(1+N*z)*(V-Vbar),"source53/Ibar_gap")
    eq(N*r+i*g-(T+i),-(1-r)*T+i*(f*r+g-1),
       "source53/ybar_bad_branch_contradiction")
    C0=1+i+T*P0/f+alpha*v*ss
    C1=T*g*e/f-1+alpha*v*e
    eq((alpha*GA-UA).subs({H:1,gamma:(F-g*e*beta)/f}),C0+C1*beta,
       "source53/mean_compensation")
    endpoint=(alpha*f*(R0*(d+e*i)+z*i)
              +alpha*T*(R0*e+z*(1+d*g))
              +alpha*P0-h*F+T*g*e*(1+i+h)
              +alpha*v*f*(d*(1+alpha*z)+e*(h+i)))
    eq(f*Dsrc*(C0+C1*beta53),endpoint,"source53/endpoint_identity")
    eq(T*(1+i+h)-h*(1+i+T),alpha*(1+i),
       "source53/strict_endpoint_remainder")
    eq(ss*Dsrc-e*U,d*(1+alpha*z)+e*(h+i),
       "source53/optional_v_endpoint_increment")

    # Mean-growth affinity for all possible source and terminal pairs.
    lam=s.symbols("lam")
    for pool in ((37,39,45),(37,39,53),(28,29,60)):
        for left,right in itertools.combinations(pool,2):
            mean=lam*faces[left][0]+(1-lam)*faces[right][0]
            expected=lam*faces[left][1]+(1-lam)*faces[right][1]
            for row in range(6):
                eq(growth(mean)[row],expected[row],
                   f"affinity/{left}/{right}/row{row}")

    reject(k*terminal_rates[0]/D,
           ((k*a)/D)*X+p*V+w-terminal_rates[5]/D,
           "control/omit_optional_t_from_q")
    reject(k*terminal_rates[0]/D,
           q*X+(l/D)*V+w-terminal_rates[5]/D,
           "control/omit_optional_u_from_p")
    reject(terminal_rates[1],1-c*w,"control/omit_optional_v_terminal_growth")
    reject(f*Dsrc*(C0+C1*beta53),endpoint-
           alpha*v*f*(d*(1+alpha*z)+e*(h+i)),
           "control/omit_optional_v_source53_increment")
    reject(K-K0,(d*c*f+e*J)*(k-l*V-w)/(1+l*J),
           "control/omit_terminal_t_population")
    sources=set()
    for pool in ((37,39,45),(37,39,53)):
        for size in range(1,4):
            sources.update(itertools.combinations(pool,size))
    terminals=[combo for size in range(1,4)
               for combo in itertools.combinations((28,29,60),size)]
    families=sorted([sorted(source+(43,58)+terminal)
                     for source in sources for terminal in terminals])
    if len(sources)!=11 or len(families)!=77 or len({tuple(x) for x in families})!=77:
        raise AssertionError("local-family count")
    return {"status":"PASS","scope":"Local identities and 77-family theorem only; no class verdict",
            "optional_positions":[[0,4,"u"],[1,2,"v"],[5,2,"t"]],
            "literal_matrix":str(B),"identity_count":len(identities),
            "identities":identities,"positive_polynomials":positives,
            "negative_controls":controls,"faces":encoded,
            "source_subsets":[list(x) for x in sorted(sources)],
            "local_families":families,"local_family_count":len(families),
            "source_hashes":{str(path):sha(path) for path in (HERE/"PROOF.md",HERE/"verify.py")},
            "runtime":{"python":sys.executable,"python_version":sys.version,
                       "sympy_version":s.__version__,"sympy_path":s.__file__},
            "elapsed_seconds":time.monotonic()-started}


if __name__ == "__main__":
    result=verify()
    output=HERE/"verification.json"
    output.write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
    print(json.dumps({"status":result["status"],"identity_count":result["identity_count"],
                      "local_family_count":result["local_family_count"],
                      "elapsed_seconds":result["elapsed_seconds"],"output":str(output)}))
