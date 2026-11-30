# Joint positive/negative input rectangle: 54a528630:540408400

All ordinary letters a,b,c,d,e,f,g,h,i,j,l are positive; m,n>=0. The application has m,n>0. Normalize the positive full equilibrium to1 and the diagonal to-1:

    B=[-1,0,a,0,b,0;
       0,-1,0,c,-d,n;
       -e,0,-1,0,0,0;
       -m,-f,g,-1,0,-h;
       -i,j,0,0,-1,0;
       0,0,0,l,0,-1], r=-B1.

This is an extension of the frozen correlated-four proof. It does not add edges to a permanence verdict without proof. The profile-to-canonical permutation is(5,3,0,4,2,1). Mandatory profile faces are7,27,45 and either57, or56 with optional60; face23 is optionally added in the56 branch. Every selected face is physical. Require the four positive gains g4(7),g5(27),g1(45),g2(56/57), and weak g3(7)<=0. In the56 branch also require g0(56)<=0, and g0(60)>0 when60 is selected. Only the four-core57 family is needed here. Root2 uses the separate already proved root2_shared family with eps,mu>0.

## 1. Actual coordinates and the four-core certificate

Set A=1+ae,L=1+bi,M=A+bi,B0=be,u=a/b,q=bi,mu=bm,H=1+hl,C=c+nl. At face27 write x1=1+t,x3=1+Z. The exact rates are

    GA=M/A+j(d-c-n), UA=l-1,
    EB=(B0*j*t-M)/L, GB=1+lZ,
    GC=H(1+d)+C(f+(gB0+mu)/A), VC=j-M/A,
    GDv=(M+B0*j)/L,
    IDv=[d(ai-j)/L-1]H-C(f-g)-C*mu(u+j)/L.

GC and IDv are H-cleared row1 quantities. GDv,IDv are algebraic face57 expressions; their use in the56 branch does not assume physical57.

Saturation forces UA,EB,VC positive. Thus l>1,t>0,j>M/A>1 and v=jt-u>0. Actual resident equations give

    Z=(t+n)/c+du/c+dv/(Lc),
    h=Z+g+ft+mu*v/L.

The weak source row is

    1+Z+g(1+B0/A)+mu(1/A+v/L)-f(d-c-n-t)<=0.

Consequently delta=d-c-n-t>0 and h>g. The four-rate comparison is

    GA*GDv/(EB*VC)>(t+delta)/t.

The exact numerator of

    (t+delta)*GB*GC-t*(l-1)*IDv

has denominator c^2 L^2 A and6,989 positive integer coefficients in(c,t,delta,g,f,B0,u,q,v,mu,n,l0), where l=1+l0. Its sorted-list SHA256 is21fb5e47cb2775c524ccb21c60d33839f86aa667c4cd2d5578bda062fca5c097. `mn_four.py` independently reproduces the SymPy dictionary. There are3,009 terms independent of both mu,n, so the optional-zero boundaries remain strict. This proves

    GA*GDv*GB*GC-UA*EB*VC*IDv>0.                  (F)

## 2. Actual source23 and its endpoint

Define

    Dtheta=M/A+jd, theta=GA/Dtheta,
    V=fd-(gB0+mu)/A,
    w=f(d-c-n)-1-h-(gB0+mu)/A>=0,
    PE=(c+n)fM/A+j(c+n)(gB0+mu)/A+Dtheta(1+h)>0.

The actual23 equations give x4=theta,g3=PE/Dtheta>0,g5=-UA. Also0<theta<1 and theta V=w+PE/Dtheta>w, so V>0. If lambda is the23 fraction of total7/23 mass, its row3 inequality gives0<=lambda<=w/(theta V)<1. Effective gain/loss are GA(1-lambda),UA. The zero-source endpoint is(F). The other endpoint is equivalent to

    PE*GDv*GB*GC-UA*V*EB*VC*IDv>0.                (N)

The following exact coefficient construction proves(N), including arbitrary mu>=0.

Put nu=VC>0,omega=EB>0 and use the actual-loss parameterization

    A=1+B0*u, L=1+q, M=A+q, J=M+A*nu,
    Dt=B0*J, T=A(M+L*omega), t=T/Dt,
    d=c+n+delta+t,
    Z=(t+n)/c+d(A+omega)/(B0*c),
    h=Z+g+ft+mu*(1+omega)/B0, l=1+l0.

Set Dnum=(c+n+delta)Dt+T and D=B0*Dt*c. Let Znum=D*Z, h0=D*(Z+g+ft), h1=(1+omega)Dt*c. Define the following numerator factors:

    P0=(c+n)fM A Dt D+J(c+n)gB0 Dt D
       +(M Dt+J Dnum)A(D+h0),
    P1=J(c+n)Dt D+(M Dt+J Dnum)A h1,
    GDn=A M+B0 J, GBn=D+l Znum,
    I0=Dnum(Au q-J)-A Dt L,
    GC0=A(D+l h0)(Dt+Dnum)+C(fA+gB0)D Dt,
    GC1=A l h1(Dt+Dnum)+C D Dt,
    ID0=I0(D+l h0)-C(f-g)A Dt L D,
    ID1=I0 l h1-C(Au+J)Dt D,
    UE0=l0(fDnum A-gB0 Dt)D, UE1=-l0 Dt D.

Thus PE=(P0+mu P1)/(A^2 Dt D), GDv=GDn/(AL), GB=GBn/D, GC=(GC0+mu GC1)/(A D Dt), IDv=(ID0+mu ID1)/(A Dt L D), and UA V=(UE0+mu UE1)/(A Dt D). Clearing the positive denominator A^4 L Dt^2 D^3 in(N) gives

    N(mu)=(P0+mu P1)GDn GBn(GC0+mu GC1)
          -(UE0+mu UE1)omega nu(ID0+mu ID1)A^2D.

N(0) is exactly the frozen positive-input source endpoint:3,100,926 positive coefficients, hash ab6e1530f00c032e43275b1ed8ac23aa2d55f0eb655912cec16cb69723858ce8, replayed by public gain_nested_endpoint.py.

`mn_source.py` constructs the reduced coefficient of mu divided by the positive factor J Dt c, and of mu^2 divided by J Dt^2 c^2. In variables(c,delta,g,f,B0,u,q,nu,omega,l0,n), they have respectively561,156 and89,047 positive coefficients, with hashes

    caffbabdd8a8e42ed4da912a46251a48e16c6963ad7fcb15172c084def625301,
    e2918f78f4454096a5fa2e641abfbc2ce6cb86768e1044d68886ac81c848933d.

Their n-free terms number265,380 and45,488. These explicit positive polynomials prove(N). Independent rational clearing and coefficient comparison are separate audit records; mere solver status is not this proof. Affine interpolation in lambda now proves the virtual-source gap for every allowed actual source fraction, with UAs=UA>0 and GAs=GA(1-lambda)>0.

## 3. Physical56 and the optional terminal60

This is the b-interval argument with C=c+nl, not an assumption that57 is feasible. Hold u,B0,q,mu and other reduced coefficients fixed. Let

    b0=L/(u+j), b1=q/(j-1), S5=H+l(f-g)>0.

The weak g0(56)<=0 gives b>=b0. Its physical x4=1+q/b-j>0 gives b<b1. Since j>M/A, b1<A. Its physical x5 condition is N5(b)=b S5+l mu>0, which stays positive at b1. Its gain and cleared loss are

    GD=1+B0/b,
    IDb=[dq-b(dj+1)]H-bC(f-g)-C mu.

For each actual source fraction, the cleared gap

    F(b)=GAs(b+B0)GB GC-UA EB VC IDb

is affine in b. At b0 it is strictly positive by the virtual-source certificate. At b1,

    l IDb(b1)+C N5(b1)
      =-b1 H[l(d+1-n)-c]<0,

because l>1 and d>c+n. Hence IDb(b1)<0 and F(b1)>0. Affine interpolation proves the physical56 gap.

For terminal60, set I=1+e and Delta=a+bj-L>=0. Actual growths are g0(56)=-Delta,g0(60)=-Delta+aI, and the H-cleared losses are ID and ID-CgI. For the60 fraction rho, row0 gives0<=rho<=Delta/(aI)<1. The strict bound uses its guarded positive g0 when60 is present. The upper-endpoint gain GE=aI-Delta=M-bj is positive; the loss IE=aID-CgDelta need not have a prescribed sign. The exact identity is

    L(GE IDv-GDv IE)
      =Delta[(djA+M)H+C(Mf+gB0j)+Cj mu]>=0.

Cross multiplication transfers the virtual strict gap to this terminal endpoint without assuming IDv or IE positive. The56 endpoint and affine interpolation in rho prove the gap for the actual terminal mixture. The four saturated growth rows would force the opposite product inequality, a contradiction.

## 4. Scope and evidence

The five profile families are(7,27,45,57), and(7,27,45,56) with optional23,60 independently. Their canonical families are(41,51,54,60), and(22,41,51,60) with optional45,23. Root2 separately uses the literal root2_shared template with eps,mu>0, as verified in broad/root2-template-bindings.json. It is not inferred from graph containment.

`mn_identities.py` verifies64 actual matrix, source, loss, and terminal identities. `mn_four.py` verifies the6,989-term four-gap. `mn_source.py` and its independent exact replays verify the650,203 new source coefficients, with the pre-existing3,100,926-term base as an explicit dependency. The written sign argument and concrete coverage remain distinguished from the generic Lean affine-interpolation lemmas. Whole-class status is established only by the separate complete fresh-root replay.
