# Uniform core exclusion for 34e8b0220:304080020

This proves a guarded five-support exclusion for all positive interaction magnitudes. The proof allows either sign of the auxiliary quantity M; it does not assume M>0. The exact replay `case34_certificate.py` checks 55 polynomial identities (five principal determinants, thirty face equations, twenty further identities) using integer polynomial dictionaries, including the concavity interpolation identity. Full class closure separately requires complete root and selector coverage.

## Matrix, coordinates, and assumptions

In zero-based notation, the old-to-canonical species permutation is (0,1,4,2,3,5). Old supports (12,28,41,49,50) are canonical (20,28,37,41,42). After normalizing the full positive equilibrium to one and the diagonal to -1 by positive column and row scalings, the old-coordinate matrix is

    [-1, 0, 0, 0, 0, a]
    [ 0,-1, s, 0,-b, 0]
    [ 0, 0,-1, c, 0, 0]
    [ 0, 0,-d,-1, 0,-f]
    [ 0, g,ell,0,-1,-h]
    [-i, 0, 0, j, k,-1].

All twelve named magnitudes are strictly positive and r=-B*1. Require positive resident equilibria on the five selected supports and the growth guards

    lambda1(50)>0, lambda3(41)>0, lambda4(49)>0,
    lambda6(28)>0, lambda2(49)<=0.                         (G)

We prove that no strictly positive mixture on these supports has nonpositive mean growth in every row. In fact only mean-growth rows 1,3,4,5,6 are used; the row2 condition in (G) is an individual face-growth guard, not a mean-growth inequality. No additional sign assumption on lambda2(28), or on M below, is used.

## Exact face formulas

Define

    P=1+ai, Q=1+bg, T=1+cd, D41=P+jf,
    D=P+kh, DB=Q+kh, S=g+ell, I=i-j,
    W=j+kS, M=hj-SP, E=ell+gs, Z=QI-kE,
    R1=D-aW, ds=(s-1)D+bM,
    R=T(1-g+h)+ell*c*f,
    U=T(1+i-k)+jf, V=U+kR,
    G=D41+c(dP+fk), F=(1-S)D41-h(jd-k),
    H=(1+d)D+fW, J=DB+aZ, K=(1+d)DB-fZ.

The principal determinants on the selected supports are T,T,D41,D,DB, all positive. Divide the following resident numerators by the corresponding denominator:

|Support|Resident numerators|
|---|---|
|12|x3=T+cf, x4=T+f|
|28|x3=T+cf, x4=T+f, x5=R|
|41|x1=D41+a(jd-k), x4=D41+dP+fk, x6=D41+jd-k|
|49|x1=R1, x5=D+M, x6=D-W|
|50|x2=(1-s)DB+b(E+hI), x5=DB-E-hI, x6=DB+Z|

With the same denominator convention, the growth numerators are

|Support|1|2|3|4|5|6|
|---|---|---|---|---|---|---|
|12|(1-a)T|(1+b)T+scf|0|0|R|U|
|28|(1-a)T|(1+b)T+scf-bR|0|0|0|V|
|41|0|(1+b-s)D41|G|0|F|0|
|49|0|-ds|(1-c)D|H|0|0|
|50|J|0|(1-c)DB|K|0|0|

These are checked by direct multiplication of the normalized matrix and the resident numerator vectors. Thus (G) gives G,H,J,V>0 and ds>=0; feasibility gives R,R1>0.

## Eliminate the weights

Suppose a saturated mixture exists, and scale the positive weights on (12,28,41,49,50) to (1,t,v,w,z). Saturation in rows1,3,4,5,6 forces a,c>1 and K,F,U<0. Since K=(1+d)DB-fZ<0, Z>0, hence I>0 and i>j. Set p=f/T>0. The condition U<0 gives

    k>1+i+jp>1+i>j.                                     (1)

The same five elementary weight bounds as in CASE36-PROOF.md give

    N:=G*H*J*V+(c-1)(a-1)(H*DB-K*D)*k*T*F<=0.           (2)

Explicitly they are t<=-U/V, v>=R*D41/[T*(-F)],
 z<=(a-1)DB(1+t)/J, w<=(-K)Dz/(HDB), and
 Gv/D41<=(c-1)(w+z). Substitution and V-U=kR cancel only positive denominators and R>0. The verifier checks the denominator-clearing identity.

Write A=a-1>0 and C=c-1>0, and introduce

    Ga=P+p(j+ck), Va=1+i+k(h-g)+jp+kell*cp,
    H0=D/c+pW, K0=DB/c-pZ, L0=H0*DB-K0*D=p(WDB+ZD),
    Fc=(1-S)P+h(k+j/c), rho=h/c-p(1-S).

Then

    G=TGa, V=TVa,
    H=CD/c+TH0, K=CDB/c+TK0, F=Fc-Tj*rho,
    N=T^2*(N0+T*N1),
    N0=Ga*J*Va*CD/c+CA*L0*k*Fc,
    N1=Ga*J*Va*H0-CA*L0*k*j*rho.                        (3)

Crucially, no sign of M is needed to prove Fc>0:

    Fc=R1+aj+S(ak-P)+hj/c>0,

because ak-P=a(k-i)-1>a-1>0 by (1). As F<0, rho>0. All factors in N0 are positive, including L0 because W,Z>0. Therefore (2) would force N1<0.

## Compress the weak guard into one strict ratio inequality

The exact identity

    p*i*D*J-P*L0=p*k*(h*i*R1+g*ds)>0                   (4)

uses ds>=0 and R1>0. It is valid for either sign of M. Consequently

    L0/J < p*i*D/P.

Thus it suffices to prove

    Rgap:=P*Ga*Va*H0-CA*k*j*rho*p*i*D>0.                (5)

Indeed P*N1=J*Rgap+CA*k*j*rho*(p*i*D*J-P*L0)>0 by (4), contradicting (3). This replaces the earlier attempted M-positive threshold argument. There is no division by M.

## Concavity proves the remaining gap positive

Let Vbase=1+i+jp+kh, and lower Va to Vbase-kS:

    Va=(Vbase-kS)+kell(1+cp)>Vbase-kS.

Since R1=D-a(j+kS)>0 and S>0,

    0<S<Smax:=(D-aj)/(ak),   D-aj>0.                    (6)

For an auxiliary variable x define

    Q(x)=P*Ga*(Vbase-kx)*(D+cp(j+kx))
         -CA*k*j*p*i*D*(h-cp+cpx).

Direct substitution gives c*Rgap>Q(S). The coefficient of x^2 in Q is

    -P*Ga*c*p*k^2<0.

Thus Q is a strictly concave quadratic. It remains to verify positive values at the two endpoints in (6).

At x=0 an exact decomposition is

    Q(0)=P*Ga*(1+i+jp)*(D+cpj)
         +kh*[D(P*Ga-CAjpi)+P*Ga*cpj]
         +cCA*k*j*p^2*i*D >0,                          (7)

because

    P*Ga-CAjpi=P^2+p[Pj+c(Pk-Aji)+Aji]>0,
    Pk-Aji=k+i[a(k-j)+j]>0.

At x=Smax, write Q(Smax)=D*Emax/a^2. The exact numerator is

    Emax=(a+cp)P*Ga[A+aj(1+p)]
         +Akh(a+cp)[P*Ga-aCjpi]
         +aCAjpi*cp[aj+ak-P] >0.                       (8)

Here

    P*Ga-aCjpi=P^2+p[Pj+c(Pk-aji)+aji]>0,
    Pk-aji=k+ai(k-j)>0,
    aj+ak-P=a(j+k-i)-1>0

by (1). Every displayed product in (7) and (8) has positive factors. The verifier clears the endpoint denominator and checks (7), (8), and their inner decompositions exactly.

Concavity and (6) yield Q(S)>0. For completeness the exact chord identity is

    Q(x)=(1-x/Smax)Q(0)+(x/Smax)Q(Smax)
           +P*Ga*c*p*k^2*x*(Smax-x).

All three terms on the right are positive for 0<x<Smax. The verifier also checks a version of this identity with all denominators cleared. Therefore (5) holds and the contradiction is complete.

## Scope and remaining verification

The weak boundary ds=0 is included because (4) is still strict through h*i*R1>0. The proof uses all-positive coefficient magnitudes after the stated normalization, physical selected equilibria, the four strict growth guards and one weak guard (G), and strictly positive selected weights. It does not assume a sign for M, does not need row2 saturation, and does not infer a dynamical connection merely from support incidence.

The current certificate is intentionally guarded only for the exact five-support core. No enlarged selector family is required by the parent's conditional coverage run. Mathematical independent review, Lean statements for the scalar interval steps, and fresh complete root plus independent arithmetic replay remain separate integration obligations. No class verdict follows from this local note alone.
