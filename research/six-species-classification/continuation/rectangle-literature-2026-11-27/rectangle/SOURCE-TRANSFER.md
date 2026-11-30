# Source transfer with an optional negative common-resident input

This is the analytic source component for the new rectangle proof. It permits both optional coefficients k,m>=0 simultaneously. It is not a class verdict, nor a replacement for fresh finite coverage. All other displayed coefficients are strictly positive.

    B=[-1,0,a,0,b,0; 0,-1,0,c,-d,0; -e,0,-1,0,0,0;
       -m,-f,g,-1,0,-h; -i,j,0,0,-1,0; k,0,0,l,0,-1], r=-B*1.

Use display supports A7,Y23,B27,C45 and the algebraic virtual terminal57. Actual root0 uses terminal56 and may include60; the terminal/interpolation argument is separate. The physical source/core faces, the four strict cycle gains, and g3(7)<=0 imply the positive scalar domain below whenever a saturated mixture exists. No virtual face is assumed physical.

## Actual scalar parameters

Put A=1+ae,L=1+bi,M=A+bi,B0=be,u=a/b,q=bi,Q=bk,zeta=bm. Let t=x1(27)-1, Z=x3(27)-1. Saturation implies omega=EB>0, nu=VC>0 and UA>0, where

    EB=(B0*j*t-M)/L, VC=j-M/A, UA=l+Q/A-1.

The resident equations and weak guard give

    delta=d-c-t>0,
    Z=t/c+d*u/c+d*(jt-u)/(Lc)>0,
    h=Z+g+ft+zeta*(jt-u)/L,
    (jt-u)/L=(1+omega)/B0.

Indeed the weak guard becomes

    f*delta >= 1+Z+g(1+B0/A)+zeta[1/A+(jt-u)/L]>0.

All necessary scalar inequalities use only actual selected faces and nonpositive mean-growth rows. The source losses can change sign at artificial endpoints; their positivity is not assumed there.

Define

    GA=M/A+j(d-c), Dtheta=M/A+jd, theta=GA/Dtheta,
    V=fd-(gB0+zeta)/A,
    w=f(d-c)-1-h-(gB0+zeta)/A >=0,
    PE=cfM/A+jc(gB0+zeta)/A+Dtheta(1+h)>0,
    UE=(l-1)V+(Q/A)(fc+1+h), H=1+hl,
    GB=1+lZ+Q(jt-u)/L,
    GC=H(1+d)+c[f+(gB0+zeta)/A]+chQ/A,
    GDv=(M+B0j)/L,
    IDv=[d(uq-j)/L-1]H-c(f-g)-c(zeta+hQ)(u+j)/L.

The actual Y23 equations imply x4(Y)=theta, g3(Y)=PE/Dtheta=-w+theta V>0, and g5(Y)=-UA+(Q/A)theta. Thus V>0 and 0<theta<1. For its fraction lambda among A/Y masses, the row3 mean inequality gives

    0<=lambda<=lambda_max=w/(theta V)<1.

If w=0 and Y has positive mass there is already a contradiction. The effective source terms are GA(1-lambda), UA-(Q/A)theta*lambda. At lambda_max they equal PE/V,UE/V. The virtual-terminal gap is affine in lambda. We prove strict positivity at both endpoints:

    F4 = GA*GDv*GB*GC-UA*omega*nu*IDv >0,
    F5 = PE*GDv*GB*GC-UE*omega*nu*IDv >0.          (1)

The statements in (1) make no sign assumption on IDv or UE. This is important when the terminal proof later uses artificial b and mu endpoints.

## Transfer in zeta

Use the actual positive losses to parameterize j,t:

    A=1+B0u, L=1+q, M=A+q, J=M+A nu,
    T=A(M+L omega), Dt=B0J,
    j=J/A, t=T/Dt, d=c+delta+t.

Holding these positive parameters and l,Q fixed, h is affine in zeta. GB is independent of zeta. PE,GC,IDv,UE are affine in zeta. Therefore F4 is affine and F5 quadratic in zeta. Their constant terms are exactly the already verified k-family four-core and nested-source endpoint polynomials, including k=0. The old replay explicitly checks strictly positive terms surviving kappa=0, so this boundary uses no non-strict continuity inference.

For 0<=Q<A let kappa=Q/(A-Q)>=0, l0=UA>0, E=1+kappa, ln=E*l0+1,Qn=A*kappa. For Q>=A let kappa=Q/A-1>=0,l0=l>0,E=1,ln=l0,Qn=A(1+kappa). In either case l=ln/E,Q=Qn/E. These two branches cover every Q>=0,l>0 with UA>0.

The following construction defines complete finite polynomial certificates for the new coefficients. It uses B for B0 only inside the construction.

    Dnum=(c+delta)Dt+T, D=B Dt c,
    Znum=B T+Dnum(A+omega), h0=Znum+gD+fT Bc,
    h1=(1+omega)Dt c, H0=DE+h0 ln,
    P0r=cfM A B D+cgB Dt D+(MB+Dnum)A(D+h0),
    P1r=D+A(1+omega)(MB+Dnum),
    GDn=AM+BJ, GBn=DE+ln Znum+Qn(1+omega)BJc,
    GC0=A H0(Dt+Dnum)+cfD Dt A E+cgB D Dt E+ch0 Qn Dt,
    GC1r=A(1+omega)ln(Dt+Dnum)+DE+c(1+omega)Qn Dt,
    I0=Dnum(Auq-J)-A Dt L,
    ID0=I0H0-c(f-g)A Dt L D E-ch0 Qn(Au+J)Dt,
    ID1r=I0(1+omega)ln-(Au+J)DE-c(1+omega)Qn(Au+J)Dt,
    U0r=(ln-E)(fDnum A-gB Dt)Bc+Qn[(fc+1)D+h0],
    U1r=-B(ln-E)+Qn(1+omega),
    UAn=A(ln-E)+Qn, GAnr=MB+Dnum-cDt.

The three reduced increment polynomials are

    R4 = GAnr GDn GBn GC1r-UAn omega nu A B D ID1r,
    R51= GDn GBn(P0r GC1r+P1r GC0)
         -omega nu A^2 B D(U0r ID1r+U1r ID0),
    R52= GDn GBn P1r GC1r-omega nu A^2 B D U1r ID1r. (2)

Every denominator is positive. Direct rational clearing gives

    A^3 L Dt^2 D^2 E^2 F4
       = C4 + zeta*(B J^2 c)*R4,
    A^4 L Dt^2 D^3 E^2 F5
       = C5 + zeta*(B J^2 c)*R51
              +zeta^2*(B^2 J^3 c^2)*R52,          (3)

where C4,C5 are the strictly positive old constant numerators. The exact construction of C4 is the same full product with zeta=0; its positivity follows from the old four-core gap proof (whose smaller sufficient gap was independently certified). C5 is the old full nested endpoint numerator.

The complete reduced expansions of (2), in variables
(c,delta,g,f,B,u,q,nu,omega,l0,kappa), have the following strictly positive integer coefficient counts:

| Branch | R4 | R51 | R52 |
|---|---:|---:|---:|
| Q<A | 65,597 | 675,111 | 113,447 |
| Q>=A | 23,113 | 275,391 | 43,688 |

Total:1,196,347 positive coefficients, no negative or omitted remainder. Each polynomial has strictly positive terms independent of kappa. All other variables are strictly positive, so both Q=0 and Q=A boundaries are covered. As zeta>=0, (3) proves (1), and affine interpolation proves strict virtual-terminal gap positivity at every allowable source fraction lambda.

## Verification and dependencies

- affine_reduction.py independently derives the actual A7/Y23/D56/E60 formulas from the displayed matrix:18 exact SymPy identities.
- audit_source_transfer.py independently checks four rational denominator identities, four product-denominator multipliers and twelve implemented component divisions:20 exact checks.
- source_transfer_discover.py uses SymPy's sparse integer polynomial ring; source-transfer-sympy.json binds all coefficient counts/hashes.
- source_transfer_replay.py regenerates every reduced coefficient using a separate standard-library carry-checked integer engine, pins all six counts/digests and strict kappa=0 terms, and exports cached verify(). Its receipt is source-transfer-packed.json.
- The positive constant terms depend on the frozen current_four_certificate.py and nested_packed_replay.py proofs/replays from continuation/twelve-final-2026-11-27/rectangle. New increment verification alone is not the complete analytic theorem. Their exact old coefficient counts are10,556 and5,049,634 respectively.

The root agent owns the terminal/b interpolation, exact applicability guards, finite coverage, and integration. No whole-class conclusion follows from this local source theorem alone. The optional joint k,m family still needs its own exact key/matrix identification and all-root replay.
