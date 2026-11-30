# Uniform five-support exclusion for 36c8b0220:304080020

This is a new local analytic result, pending independent review and complete root/selector coverage. It is not a class verdict. `case36_certificate.py` replays 62 exact integer-polynomial identities (five determinants, thirty face equations, and twenty-seven further identities) under `python -O -B`, without a CAS or solver. The inequalities below are a written proof; they are not yet an end-to-end Lean theorem.

## Coordinates and hypothesis

The old-to-canonical species permutation is (0,1,4,2,3,5), zero based. Old supports (12,28,41,49,50) become canonical (20,28,37,41,42). Normalize the positive full equilibrium to all ones and the diagonal to -1 by positive column and row scalings. The matrix is

    [-1, 0, 0, 0, 0, a]
    [ 0,-1, 0, 0,-b, 0]
    [ 0, 0,-1, c, 0, 0]
    [ 0, 0,-d,-1, 0,-f]
    [ 0, g,ell,0,-1,-h]
    [-i, 0, n, j, k,-1].

All named coefficients are strictly positive. The same algebra below also allows n=0. Put r=-B*1. Assume each selected support has a positive resident equilibrium and

    lambda1(50)>0, lambda3(41)>0, lambda4(49)>0,
    lambda6(28)>0, lambda2(49)<=0.

The claim is that strictly positive weights on these five supports cannot have coordinatewise nonpositive mean growth. Only mean-growth rows 1,3,4,5,6 are used. Consequently the old support14 substitution remains available: adding species2 to12 does not affect its other residents; removal preserves rows1,3,4,6 and lowers row5. This statement also needs positive resident feasibility at14 and, after removal, at12, which follows directly from its decoupled resident equations. No SCC membership of12 is asserted.

## Exact face equations and weight elimination

Write

    P=1+ai, Q=1+bg, T=1+cd, D41=P+jf,
    D=P+kh, DB=Q+kh, S=g+ell, j'=j+n, I=i-j',
    W=j'+kS, M=hj'-SP, Z=QI-kell,
    R=T(1-g+h)+ell*c*f,
    U=T(1+i-k)+(j+nc)f, V=U+kR,
    G=D41+c[dP+f(k+n)], F=(1-S)D41-h(jd-k-n),
    H=(1+d)D+fW, J=DB+aZ, K=(1+d)DB-fZ.

The resident numerators, divided by T,T,D41,D,DB respectively, are

| Support | Resident numerators |
|---|---|
|12|x3=T+cf, x4=T+f|
|28|x3=T+cf, x4=T+f, x5=R|
|41|x1=D41+a(jd-k-n), x4=D41+dP+f(k+n), x6=D41+jd-k-n|
|49|x1=D-aW, x5=D+M, x6=D-W|
|50|x2=DB+b(ell+hI), x5=DB-ell-hI, x6=DB+Z|

These denominators equal det(-B_SS) and are strictly positive. The growth numerators on each support, with the same denominators, are

|Support|1|2|3|4|5|6|
|---|---|---|---|---|---|---|
|12|(1-a)T|(1+b)T|0|0|R|U|
|28|(1-a)T|(1+b)T-bR|0|0|0|V|
|41|0|(1+b)D41|G|0|F|0|
|49|0|D-bM|(1-c)D|H|0|0|
|50|J|0|(1-c)DB|K|0|0|

Suppose a saturated mixture exists and scale weights to (1,t,v,s,z). The hypotheses give R,G,H,J,V>0. Saturation forces a,c>1 and U,F,K<0. In particular K<0 implies Z>0 and hence I>0. The weak growth guard gives bM>=D, so M>0 and b>=D/M. Feasibility at49 gives R1:=D-aW>0.

The five row bounds are

    t<=-U/V,
    v>=R*D41/[T*(-F)],
    z<=(a-1)*DB*(1+t)/J,
    s<=(-K)*D*z/(H*DB),
    G*v/D41<=(c-1)*(s+z).

Combining and cancelling R>0, with V-U=kR, gives the necessary inequality

    N:=G*H*J*V+(c-1)(a-1)*(H*DB-K*D)*k*T*F <=0.       (1)

## Affine reduction

Set p=f/T>0. Then

    Ga=P+p[j+c(k+n)],
    Va=1+i+k(h-g)+p(j+nc+kell*c),
    H0=D/c+pW, K0=DB/c-pZ, L0=H0*DB-K0*D=p(W*DB+Z*D),
    Fca=(1-S)P+h(k+n+j/c), rho=h/c-p(1-S).

Direct substitution gives G=T*Ga, V=T*Va,

    H=(c-1)D/c+T*H0, K=(c-1)DB/c+T*K0,
    F=Fca-T*j*rho,
    N=T^2*(N0+T*N1),
    N0=Ga*J*Va*(c-1)D/c+(c-1)(a-1)L0*k*Fca,
    N1=Ga*J*Va*H0-(c-1)(a-1)L0*k*j*rho.              (2)

The inequality U<0 gives k>1+i+(j+nc)p. Since I>0, we have i>j'>0. As a>1, P>j'. From M>0, h>S*P/j'>S. Therefore

    Fcv:=(1-S)P+h(k+j'/c)=P+M+h(k-j'+j'/c)>0,
    Fca=Fcv+hn(1-1/c)>0.

Now F<0 implies rho>0. Also Ga,Va,H0,J,L0>0, so N0>0. Thus (1) would imply N1<0. We next show N1>0.

## The virtual gap and its q=0 positivity lemma

Define a virtual algebraic specialization of the old five-support gap by replacing its g with S=g+ell, its j with j'=j+n, and setting its old coefficient e to zero. This is a specialization of the polynomial positivity argument, not a claim that a virtual physical root has been realized. Set

    Qv=1+bS, DBv=Qv+kh, Zv=Qv*I, Jv=DBv+aZv,
    Gv=P+p(j'+ck), Vv=1+i+k(h-S)+j'p,
    Lv=p(W*DBv+Zv*D),
    Nv=Gv*Jv*Vv*H0-(c-1)(a-1)*Lv*k*j'*rho.          (3)

All displayed quantities except a priori Nv are positive. We prove Nv>0 under the already derived conditions. This supplies the previously unstated e=0 boundary specialization of FIVE-SUPPORTS.md.

Nv is affine in b. At b0=D/M, exact cancellation gives

    Jv(b0)=h*j'*R1/M,
    Lv(b0)=h*i*R1*pW/M,
    Nv(b0)=h*j'*R1/M * [Gv*Vv*H0-(c-1)(a-1)i*pW*k*rho].

The identities and strict bounds

    hGv=c(pFcv+P*rho)>cP*rho,
    Vv=k(h-S)+(1+i+j'p)>k(h-S),
    P(h-S)=h[(a-1)i+1+I]+M>h(a-1)i,
    H0>pW>0

make the bracket strictly positive.

For the slope write Jb=1+aI and E2=p(W+ID). The b-slope of Nv is S times

    Sigma=Gv*Vv*H0*Jb-(c-1)(a-1)j'*k*rho*E2.

Here S=g+ell>0. The exact cancellation

    iH0*Jb-j'*E2=iD*Jb/c-pIMk

and the identity

    Fcv*H0-rho*kM
      =[PD+PM+hB0D]/c + p[PW+M(j'+k)+hB0W] >0,
    B0=k-j'+j'/c>0,

replace the q-dependent identities of the old proof. Also

    (h-S)Jb/h>(a-1)I,

because P(h-S)>h(P-j') and (P-j')Jb-P(a-1)I=P-j'+I*Jb>0. Combining the preceding strict inequalities and dropping only positive terms gives

    Sigma > c*k*[pFcv(h-S)H0*Jb/h
                    +(a-1)rho(iH0*Jb-j'E2)]
          > c*k*p*[Fcv(h-S)H0*Jb/h-(a-1)rho*IMk]
          > c*k*p*(a-1)*I*(Fcv*H0-rho*Mk) >0.

Thus Nv has positive slope and Nv(b)>=Nv(b0)>0 for b>=b0. Every strict inequality retains a strictly positive term when the old e coefficient is zero; no strict q>0 hypothesis is being silently reused.

## Exact comparison of actual and virtual gaps

One has

    Ga-Gv=p*n(c-1)>=0,
    Va-Vv=kell(1+cp)+p*n(c-1)>0,
    Zv*DB-Z*DBv=kell(DBv+bhI)>0,
    Lv*J-L0*Jv=p*R1*kell(DBv+bhI)>0.

The last identity, with J,Jv>0, gives L0/J<Lv/Jv. Since j<=j',

    N1/J = Ga*Va*H0-(c-1)(a-1)k*j*rho*L0/J
         > Gv*Vv*H0-(c-1)(a-1)k*j'*rho*Lv/Jv
         = Nv/Jv >0.

This contradicts N1<0. It proves the claimed local exclusion, including the weak boundary lambda2(49)=0. The same comparison works when n=0 and ell>0; this is the common positive-row5-input base that may be reused by other coefficient extensions.

## Remaining integration work

An applicability guard must check the exact canonical matrix family, all physical selected supports and resident Cramer facts, the four strict growth signs and one weak sign above, and the exact selector variants proved. Complete class closure additionally requires fresh root generation and independently verified arithmetic exclusions of every other selector. This note and its 62 identities alone do not assert that full coverage has finished.
