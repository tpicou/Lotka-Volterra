= Three comparisons after moving a positive input <app-row-five>

The following three twelve-interaction classes have the same five-community obstruction geometry. Their proofs compare explicit algebraic expressions; they do not assume that permanence is preserved by adding interactions. Normalize a positive full equilibrium to $bold(1)$ and each diagonal growth coefficient to $-1$. These are algebraic scalings, with no assertion of a common time change. In the displayed coordinates use
$ B=mat(-1,0,0,0,0,a;
  0,-1,s,0,-b,0;
  0,0,-1,c,0,0;
  -m,0,-d,-1,0,-f;
  0,g,ell,0,-1,-h;
  -i,0,n,j,k,-1), quad r=-B bold(1). $
The parameters $a,b,c,d,f,g,h,i,j,k,ell$ are positive. Exactly one of $s,m,n$ is positive in the three cases below; the other two are zero. The listed permutations map displayed species to canonical species and are zero based.

#table(columns: (1.8fr, 0.7fr, 1.2fr), align: center,
  table.header([Canonical key], [Extra entry], [Permutation]),
  raw("34e8b0220:304080020"), $s>0$, $(0,1,4,2,3,5)$,
  raw("36c8b0220:304080020"), $n>0$, $(0,1,4,2,3,5)$,
  raw("6a1918a10:601008a00"), $m>0$, $(1,0,2,3,4,5)$)

Assume positive resident equilibria on $12,28,41,49,50$ and the five guards
$ lambda_1 (50)>0, quad lambda_3 (41)>0, quad lambda_4 (49)>0,
  quad lambda_6 (28)>0, quad lambda_2 (49)<=0. $
The conclusion is that no strictly positive mixture of these communities has nonpositive mean growth in rows 1,3,4,5,6. The canonical selectors are $(20,28,37,41,42)$ in the first two cases and $(12,28,42,49,50)$ in the third. Only these exact cores are needed for the complete coverage below; no enlarged-selector substitution is assumed.

== Common face equations and weight elimination

Put
$ P=1+a i, quad Q=1+b g, quad T=1+c d, quad v=f+a m, \
 D_41=P+j v, quad D=P+k h, quad D_B=Q+k h, \
 S=g+ell, quad j^star=j+n, quad I=i-j^star, quad W=j^star+k S, \
 M=h j^star-S P, quad E=ell+g s, quad Z=Q I-k E, quad R_1=D-a W, \
 R=T(1-g+h)+ell c(f+m), quad
  U=T(1+i-k)+(j+n c)(f+m), quad V=U+k R, \
 G=D_41+c(d P+v(k+n)), quad F=(1-S)D_41-h(j d-k-n), \
 H=(1+d)D+v W, quad J=D_B+a Z,
  quad K=(1+d+m)D_B-f Z. $
The five principal determinants are $T,T,D_41,D,D_B$, respectively, and are positive. On face 28 the resident species-5 numerator is $R$; on face 49 the resident species-1 numerator is $R_1$. Thus $R,R_1>0$.
#block(breakable: false)[
The used growth numerators, divided by the indicated determinant, are

#table(columns: 7, align: center,
  table.header([Support], [Denominator], [Row 1], [Row 3], [Row 4], [Row 5], [Row 6]),
  $12$, $T$, $(1-a)T$, $0$, $0$, $R$, $U$,
  $28$, $T$, $(1-a)T$, $0$, $0$, $0$, $V$,
  $41$, $D_41$, $0$, $G$, $0$, $F$, $0$,
  $49$, $D$, $0$, $(1-c)D$, $H$, $0$, $0$,
  $50$, $D_B$, $J$, $(1-c)D_B$, $K$, $0$, $0$)
]

The remaining guard is $d_s:=(s-1)D+b M>=0$, since $lambda_2 (49)=-d_s/D$. Every displayed formula follows by solving the resident linear equations; the exact checkers also verify all unused growth rows.

Suppose a positive saturated mixture exists and scale its weights to $(1,t_0,v_0,z_0,y_0)$. The guards and mean inequalities force $a,c>1$ and $U,F,K<0$. Writing $A=a-1$ and $C=c-1$, one obtains
$ t_0<=-U/V, quad v_0>=(R D_41)/(T(-F)), quad
  y_0<=(A D_B (1+t_0))/J, quad z_0<=((-K)D y_0)/(H D_B), $
$ G v_0/D_41<=C(z_0+y_0). $
All denominators are positive. Combining these inequalities and using $V-U=k R$ gives
$ N:=G H J V+C A(H D_B-K D)k T F<=0. $
Also $K<0$ implies $Z>0$ and hence $I>0$.

Set
$ p=(f+m)/T>0, quad w=m/(f+m), quad tau=1+A w, $
$ G_a=P+p tau(j+c(k+n)), quad
  V_a=1+i+k(h-g)+p(j+n c+k ell c), $
$ H_a=D/c+p tau W, quad
  K_a=D_B/c+p w D_B-p(1-w)Z, quad L_a=H_a D_B-K_a D, $
$ F_c=(1-S)P+h(k+n+j/c), quad rho_a=h/c-p tau(1-S). $
Then
$ G=T G_a, quad V=T V_a, quad
  H=C D/c+T H_a, quad K=C D_B/c+T K_a, quad
  F=F_c-T j rho_a, $
$ N=T^2(N_0+T N_1), quad
  N_0=G_a J V_a C D/c+C A L_a k F_c, $
$ N_1=G_a J V_a H_a-C A L_a k j rho_a. $
Here $k>1+i+(j+n c)p$ follows from $U<0$. In particular $a k-P>0$, and the useful identity
$ F_c=R_1+a(j+n)+S(a k-P)+h(n+j/c)>0 $
does not require $M>0$. Thus $rho_a>0$. Moreover $K_a<0$ and $L_a>0$, so $N_0>0$ and the hypothetical mixture requires $N_1<0$.

== The reference inequality at the zero-input boundary

The next algebraic lemma is the $q=0$ boundary of @app-five, with its strictness included explicitly. Let $j_0>0$, $I_0=i-j_0>0$, $k>1+i+j_0 p$, and define
$ W_0=j_0+k S, quad M_0=h j_0-S P>0, quad
  R_0=D-a W_0>0, quad b>=D/M_0, $
$ rho_0=h/c-p(1-S)>0, quad
  G_0=P+p(j_0+c k), quad V_0=1+i+j_0 p+k(h-S), $
$ H_0=D/c+p W_0, quad F_0=(1-S)P+h(k+j_0/c), $
$ Q_v=1+b S, quad D_v=Q_v+k h, quad Z_v=I_0 Q_v,
  quad J_v=D_v+a Z_v, quad L_v=p(W_0 D_v+Z_v D). $
Then
$ N_v:=G_0 J_v V_0 H_0-C A k j_0 rho_0 L_v>0. $
Indeed $P>j_0$ and $M_0>0$ give $h>S$. With $B_0=k-j_0+j_0/c>0$, one has $F_0=P+M_0+h B_0>0$. At $b_0=D/M_0$,
$ J_v (b_0)=(h j_0 R_0)/M_0, quad
  L_v (b_0)=(h i R_0 p W_0)/M_0, $
$ N_v (b_0)=(h j_0 R_0)/M_0
 (G_0 V_0 H_0-C A i k rho_0 p W_0)>0. $
The strict bracket follows from
$ h G_0=c(p F_0+P rho_0)>c P rho_0, quad
  V_0>k(h-S), quad P(h-S)>h A i, quad H_0>p W_0. $

For completeness, $N_v$ is affine in $b$ and its slope is $S Sigma$, where, with $J_b=1+a I_0$ and $E_2=p(W_0+I_0 D)$,
$ Sigma=G_0 V_0 H_0 J_b-C A j_0 k rho_0 E_2. $
The exact identities
$ i H_0 J_b-j_0 E_2=i D J_b/c-p I_0 M_0 k, $
$ F_0 H_0-rho_0 k M_0
 =(P D+P M_0+h B_0 D)/c
  +p(P W_0+M_0 (j_0+k)+h B_0 W_0)>0 $
and $(h-S)J_b/h>A I_0$ give
$ Sigma>c k(p F_0 (h-S)H_0 J_b/h
       +A rho_0 (i H_0 J_b-j_0 E_2)) $
$ Sigma>c k p(F_0 (h-S)H_0 J_b/h-A rho_0 I_0 M_0 k)
       $
$ Sigma>c k p A I_0 (F_0 H_0-rho_0 M_0 k)>0. $
The bound on $(h-S)J_b/h$ follows from $P(h-S)>h(P-j_0)$ and
$(P-j_0)J_b-P A I_0=P-j_0+I_0 J_b>0$. This proves the lemma without assuming that a reference physical root is realized or that the old positive coefficient $q$ remains nonzero.

== Additional benefit from species 3 to species 6

For #raw("36c8b0220:304080020"), take $s=m=0$, $n>0$, and apply the reference lemma with $j_0=j+n$. The weak guard gives $M>0$ and $b>=D/M$, and all reference hypotheses follow from the common inequalities. In particular $rho_0=rho_a$, and $k>1+i+(j+n c)p>1+i+j_0 p$.

Here $L_a=p(W D_B+Z D)$. The exact comparisons are
$ G_a-G_0=p n(c-1)>=0, quad
  V_a-V_0=k ell(1+c p)+p n(c-1)>0, $
$ L_v J-L_a J_v=p R_1 k ell(D_v+b h I)>0. $
All divisors and factors are positive. Therefore $L_a/J<L_v/J_v$, and $j<=j_0$ gives
$ N_1/J=G_a V_a H_a-C A k j rho_a L_a/J
       >G_0 V_0 H_0-C A k j_0 rho_0 L_v/J_v=N_v/J_v>0. $
This contradicts $N_1<0$.

== Additional inhibition of species 4 by species 1

For #raw("6a1918a10:601008a00"), take $s=n=0$, $m>0$. Then $0<w<1$, $tau>1$, $j^star=j$, $M>0$, and $b>=D/M$. First remove $m$ algebraically while keeping $p=(f+m)/T$ fixed. Define
$ G_m=P+p(j+c k), quad H_m=D/c+p W, quad K_m=D_B/c-p Z, $
$ L_m=p(W D_B+Z D), quad rho_m=h/c-p(1-S), $
$ N_m=G_m J V_a H_m-C A k j rho_m L_m. $
The identities
$ tau rho_m=rho_a+(tau-1)h/c, quad
  L_a=(1-w)L_m-p w R_1 D_B, quad H_a-H_m=p(tau-1)W $
give $rho_m>0$, $L_m>L_a>0$ and $H_a>H_m$. Furthermore
$ G_a rho_m-G_m rho_a=p(tau-1)Z_c/c>0, $
$ Z_c=h(j+c k)+c P(1-S)=h(j+c(k-j))+c(P+M)>0. $
Thus $N_1/rho_a>N_m/rho_m$. This comparison needs no feasible equilibrium on a reference face 41.

Apply the reference lemma with $j_0=j$, $rho_0=rho_m$, $G_0=G_m$ and $H_0=H_m$. Its other hypotheses follow from $k>1+i+j p$ and the common guards. The remaining differences are
$ V_a-V_0=k ell(1+c p)>0, quad
  L_v J-L_m J_v=p R_1 k ell(D_v+b h I)>0. $
Consequently $N_m/J>N_v/J_v>0$, and hence $N_1>0$, again a contradiction.

== Additional benefit from species 3 to species 2

For #raw("34e8b0220:304080020"), take $m=n=0$, $s>0$. The weak guard $d_s>=0$ does not force $M>0$. Instead the exact identity
$ p i D J-P L_a=p k(h i R_1+g d_s)>0 $
gives $L_a/J<p i D/P$ without dividing by $M$. It is enough to prove
$ R_g:=P G_a V_a H_a-C A k j rho_a p i D>0, $
since $P N_1=J R_g+C A k j rho_a (p i D J-P L_a)>0$.

Put $V_b=1+i+j p+k h$ and $S_max=(D-a j)/(a k)$. The resident condition $R_1>0$ gives $0<S<S_max$, while
$ V_a=V_b-k S+k ell(1+c p)>V_b-k S. $
For an auxiliary $x$ define
$ Q_2 (x)=P G_a (V_b-k x)(D+c p(j+k x))
  -C A k j p i D(h-c p+c p x). $
Then $c R_g>Q_2 (S)$ and the quadratic coefficient is $-P G_a c p k^2<0$. Its lower endpoint is
$ Q_2 (0)=P G_a (1+i+j p)(D+c p j)
 +k h(D(P G_a-C A j p i)+P G_a c p j)
 +c C A k j p^2 i D>0. $
At the upper endpoint,
$ Q_2 (S_max)=D E_max/a^2, $
$ E_max &=(a+c p)P G_a (A+a j(1+p)) \
 &quad +A k h(a+c p)(P G_a-a C j p i) \
 &quad +a C A j p i c p(a j+a k-P)>0. $
The needed positive factors follow from $k>1+i+j p$ and
$ P G_a-a C j p i=P^2+p j(P+a i)+c p(k P-a j i)>0, $
$ k P-a j i=k+a i(k-j)>0, quad a j+a k-P=a(j+k-i)-1>0. $
Also $P G_a-C A j p i>P G_a-a C j p i$. Finally the exact chord identity
$ Q_2 (x)=(1-x/S_max)Q_2 (0)+(x/S_max)Q_2 (S_max)
    +P G_a c p k^2 x(S_max-x) $
proves $Q_2 (S)>0$. This completes the third exclusion, including the equality case $d_s=0$, for which the ratio numerator remains strictly positive through $h i R_1$.

== Verification scope

The three integer-polynomial verifiers replay 55, 62 and 66 identities, respectively: 183 in total. All 183 also pass an independent SymPy arithmetic backend. Independent direct resident-matrix inversions check the supplied face formulas separately from the certificate backend. The scalar concavity implication is covered by the existing Lean interval-quadratic theorem; the generic five-row weight bound is covered by #raw("FiveSupportReduction"). Four additional Lean lemmas in #raw("FiveRowInterval") verify six-row compression, reconstruction of positive weights, signed interval constraints and a favorable-endpoint rule. They are reusable algebraic results, not a formalization of these complete case-specific proofs.

Complete fresh coverage has 35 roots and 112 obligations: fifteen guarded analytic exclusions and 97 arithmetic refutations. The class #raw("34e8b0220:304080020") contributes seventeen roots and 82 obligations, including ten analytic uses. The other two classes each contribute nine roots and fifteen obligations, with one analytic use for #raw("36c8b0220:304080020") and four for #raw("6a1918a10:601008a00"). Every arithmetic refutation is independently checked by Z3 and proof-checking cvc5. The case-specific domain and positivity arguments remain the written proofs above, supported by exact identities; the ecological reduction and full root coverage are separate verification layers.
