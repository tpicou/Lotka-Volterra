= A compensated four-support inequality <app-gain-four>

Add $B_(1 4)=ell>0$ to the normalized matrix in @app-eleven, retaining $r=-B bold(1)$. Its old species map to canonical species $(3,1,2,5,4,6)$, giving #raw("6a5988810:a0980010"). We prove the required exclusion on old supports $17,42,44,52$, and on the variants obtained by adding 21, replacing 42 by 43, or selecting both 42 and 43. All selected resident equilibria and the full equilibrium are positive. When 42 is selected the analytic argument uses $G>0$, the species-5 growth numerator at 42; its complementary sign branch is checked separately.

Retain the notation of @app-eleven and put
$ V=1+i d, quad U=i c+k, quad V_2=e V+f U, quad
  A'=A+c g ell, quad E'_1=E_1+ell f q, quad E'_2=E_2+ell V_2, $
$ F'=F+ell D_3, quad L_17=(1-i+j)D_0+k(h+g ell). $
Faces 42,44,52 retain their residents and positive determinants. The resident numerators at 17 become $D_0+a h-ell$ and $D_0-h-g ell$. Its species-3 and species-6 growth numerators are $A',L_17$; the changed species-1 growths at 42,44,52 are $E'_1,E'_2,-F'$. These substitutions are verified against the actual matrix.

The same mean-row arguments give $B,C>0$, $b>1$, $i>1+j$, and hence
$ u=f-1-e>0, quad t=i-1-j>0, quad q=k-i>0,
  quad delta=d q-1-c>0. $
The last inequality follows from $B=delta E-(1+c)j f>0$. Define
$ Z=(1+c g)D_3-(c h+d)N_3>0, quad
  J_0=D_0 D_2+h N_2=(D_0-h)D_2+h(D_2+N_2)>0. $
These signs follow from the actual residents at 17,44,52. In particular, no old coefficient substitution is imported without its row or feasibility argument.

*Combining 17 and 21.* Face 21 retains the populations at 17 and adds species 3 with numerator $A'$. Its species-6 growth numerator is
$ overline(A)=(1+i d+j)D_0+U(h+g ell)=L_17+i A'>0. $
For determinant-rescaled weights $v_17,v_21$, row 6 gives
$ i A'v_17>=overline(A)(v_17+v_21). $
Thus the combined mass has effective species-3 gain at least $overline(A)/i$; the other used rows agree. Both the ordinary and combined cases are described by
#table(columns: 5, stroke: none, inset: 3pt,
  [Case], [$sigma$], [$alpha$], [$omega$], [$A_0=omega D_0+alpha h$],
  [17 only], [$1$], [$c$], [$1+d$], [$A$],
  [17 and 21], [$i$], [$U$], [$1+i d+j$], [$overline(A)_0$])
The effective gain is $(A_0+alpha g ell)/sigma$. Both rows have $omega>sigma d$.

*Necessary gap when 42 is selected.* Under $G>0$, row 5 gives $H>0$. Eliminating the weights as in @app-eleven gives
$ P(ell)=D(A_0+alpha g ell)(E'_1 H+E'_2 G)-sigma F'C B H<=0. $
Put $Y=f q H+V_2 G>0$ and $W=D_2 N_1-D_1 N_2=i B+j e X>0$. Exact expansion yields
$ P(ell)=P_0+ell L+ell^2 D alpha g Y, $
$ L=D alpha g(1+a)h W+D A_0 Y-sigma D_3 C B H. $
Here $P_0>0$. For the ordinary row this is the original four-support inequality. For the combined row it uses the separate effective-gain certificate in @app-twelve:
$ Pi=i d E(D overline(A)_0-j C H)+j e b f D overline(A)_0>0. $
Indeed $P_0<=0$ would force $F>0$ and the earlier comparison would give $Pi<0$. The two positive expansions of $Pi$ contain 39,804 coefficients; this dependency is distinct from the ordinary certificate's 19,895 coefficients.

For $g<=1$, one already has $L>0$. Use $G>=h q E$, $H<h j e$, $B<d q E$, $C<f D_0$, $D>(1+e)D_3$, $A_0>sigma d D_0$, $V_2>f U$, and $U>j$. These imply $D A_0 V_2 G>sigma D_3 C B H$, while the other term of $L$ is positive. It remains to treat $g>1$.

*A concave quadratic in a growth slack.* Write
$ rho=h q+1-g, quad T=d k-c=V+delta, quad
  W_E=q D_2-N_2=i delta+j(f q+e)>0. $
The exact resident identity is
$ T rho=Z+delta(1+h k)+j(d+h c). $
Thus $rho>0$. The slope of $L$ in $E$ is
$ L_E=D alpha g(1+a)h W_E+D A_0 V_2 rho-sigma D_3 C delta H. $
The essential compensation is
$ L_E=D_0 S+D alpha h((g-1)W_E+V_2 rho), $
$ S=D(alpha h W_E+omega V_2 rho)-sigma D_3 u delta H. $
It is unnecessary to require the separate factor $i D A-j D_3 C$ to be nonnegative; it can be negative at feasible coefficients.

Hold all parameters except $g$ fixed and replace $rho$ by $r$, so $g=1+h q-r$. Then
$ D(r)=(1+e)D_3+f(U(1+h q-r)+j), quad H(r)=h W_E-r D_2. $
The expression $S(r)$ is a strictly concave quadratic, with quadratic coefficient $-f U omega V_2<0$. Positivity of $Z,H$ and $g-1$ puts the actual point strictly inside
$ r_0=(delta(1+h k)+j(d+h c))/T < rho < r_1=min(h q,h W_E/D_2). $
At the upper endpoint with $H(r_1)=0$, positivity of $S(r_1)$ is immediate; $g(r_1)>=1$ ensures $D(r_1)>0$. At the other possible endpoint $g(r_1)=1$, use $H(r_1)<h j e$, $u<f$ and $delta<d q$. If $H(r_1)<=0$ the result is immediate; otherwise
$ S(r_1)>D_3 f h q((1+e)omega U-sigma d j e)>0. $
The final inequality follows from $omega>sigma d$ and $U>j$.

The lower endpoint has an exact positive-coefficient certificate. Substitute $f=1+e+u$, $i=1+j+t$, $q=(1+c+delta)/d$. In the ordinary case $T^2 d^4 S(r_0)$ has 8,752 positive integer coefficients; in the combined case $T^2 d^5 S(r_0)$ has 13,771. All eight variables $c,d,e,h,j,u,t,delta$ and both clearing factors are strictly positive. Independent sparse-integer and symbolic computations agree on every coefficient. Thus $S(r_0)>0$. Concavity bounds $S$ below by the positive chord between its endpoint values, proving $S(rho)>0$ and $L_E>0$. This slope assertion uses $H,Z>0$, but does not require $G>0$.

To finish the 42 case, put $E_0=(g-1)j f/rho$. Since $G=rho E-(g-1)j f>0$, one has $E>E_0$. The exact boundary value is
$ L(E_0)=f q H N/rho, $
$ N=rho(D A_0+j d sigma D_3 C)+j h(D alpha g(1+a)-sigma D_3 C delta). $
Substitution of the resident identity gives
$ T N=Z(D A_0+j d sigma D_3 C)
  +delta(1+h k)D A_0+j(d+h c)D A_0 $
$ quad +j sigma D_3 C delta(d+h c)+j^2 d sigma D_3 C(d+h c)
  +j h T D alpha g(1+a)>0. $
Hence $L(E_0)>0$, and its positive slope gives $L>0$. Consequently $P(ell)>P_0>0$, contradicting the necessary gap. Feasibility at the artificial threshold $E_0$ is not assumed.

*Replacing 42 by 43.* The resident block at 42 is unchanged by adding species 1; at 43 its population numerator is $E'_1$. Its species-5 numerator is
$ G'=G+g E'_1=G_p+g ell f q, quad G_p=D_0 D_1+h q E>0. $
Thus $H>0$ without a sign assumption on $G$. The necessary gap becomes
$ P_43 (ell)=D(A_0+alpha g ell)(E_2+ell V_2)(G_p+g ell f q)
  -sigma(F+ell D_3)C B H<=0. $
Its constant term is positive. For $G>0$, use $g E_2-H=J_0>0$ to compare with $P_0$. For $G<=0$, a nonpositive constant term would imply $D A_0 D_1<sigma h j C B$, using $H<g E_2$, $G_p>a g D_1$ and $F<a h j$. The bounds $h q E<=(g-1)D_1$, $D>f g U$, $A_0>sigma d D_0$, $C<f D_0$ and $B<d q E$ then force $U<j$, a contradiction.

The quadratic and cubic coefficients of $P_43$ are positive. Its linear coefficient is
$ L_43=D alpha g E_2 G_p+D A_0 (V_2 G_p+E_2 g f q)-sigma D_3 C B H. $
For $g>1$, its slope satisfies
$ (L_43)_E=L_E+D alpha g(1+a)J_0+D A_0 V_2 g(1+a)>0. $
At $E_b=(1+c)j f/delta$, the negative term vanishes because $B=0$, while $G_p (E_b)>0$. Hence $L_43 (E_b)>0$, and the actual $B>0$ gives $E>E_b$. For $g>1$ the preceding slope proof therefore makes $P_43>0$ for either sign of $G$. For $g<=1$, $G>0$ automatically and $g E'_2-H=J_0+g ell V_2>0$ gives a direct strict comparison with $P$. Both cases contradict the necessary inequality.

If both 42 and 43 are selected and $G>0$, combine their weights in row 3. After eliminating the weight at 44, their row-1 coefficients are $E'_1 H+E'_2 G$ and $E'_2 G'$. The second exceeds the first by $E'_1 (J_0+g ell V_2)>0$; lowering it to the first yields exactly the already excluded gap. The effective-gain reduction handles an additional 21 in the same way.

*Verification and scope.* The helper recognizes six exact support families, requires every selected resident Cramer sign, and checks the coefficient pattern and physical scope. For families containing 42, a missing $G>0$ guard is accepted only if propagating $G<=0$ and applying the existing finite rules refutes that complementary branch. It does not assume this split succeeds for arbitrary families. The exact checks include six principal determinants, 36 face equations, the effective-gain identity, 39 further polynomial identities, both new positive endpoint expansions and the two older constant-term certificates. Independent symbolic reconstruction verifies both new coefficient dictionaries. Lean verifies the generic weight-elimination and concave-interval implications separately. The pattern-specific inequality argument and ecological application are supplied by the written proof and exact computations, not claimed as an end-to-end Lean formalization. Complete fresh root and selector coverage, with independent arithmetic replay, is a separate requirement.
The complete class certificate covers ten regenerated roots and 31 obligations: 14 analytic selector exclusions and 17 arithmetic refutations (ten grouped, five ratio, and two guarded chart obligations). The arithmetic assertions pass both Z3 and proof-checking cvc5, including all three controls. One ratio subset is transported by exact assertion equality from another root and independently replayed in both solvers; no additional hypothesis is introduced.
