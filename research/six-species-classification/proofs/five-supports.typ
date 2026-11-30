= A five-support inequality at the remaining sparse pattern <app-five>

Consider the normalized interaction matrix
$ B=mat(-1,0,0,0,0,a; 0,-1,0,0,-b,0; 0,0,-1,c,0,0;
  0,0,-d,-1,e,-f; 0,g,0,0,-1,-h; -i,0,0,j,k,-1), quad r=-B bold(1), $
with all eleven magnitudes positive. It represents #raw("66a908420:602008020"). Normalizing a given positive equilibrium to $bold(1)$ and each growth row to diagonal $-1$ preserves all resident supports, invasion signs and saturated-mixture inequalities.

*Lemma.* Let $12,28,41,49,50$ be feasible resident supports, encoded as in @app-eleven. Suppose
$ lambda_1 (50)>0, quad lambda_3 (41)>0, quad lambda_4 (49)>0,
  quad lambda_6 (28)>0, quad lambda_2 (49)<=0. $
No positive mixture of these five growth columns has nonpositive means in all of rows 1,3,4,5,6. The conclusion also holds if 14 replaces 12, or if both 12 and 14 are included. The weak inequality at species 2 includes equality. The assertion concerns these selected communities and does not require a price bound at any additional community.

*Face algebra and weight elimination.* Put
$ P=1+a i, quad Q=1+b g, quad T=1+c d, quad
  D_41=P+j f, quad D_A=P+k h, quad D_B=Q+h k, quad r_5=1-g+h. $
The positive principal determinants at 12,14,28,41,49,50 are $T,T,T,D_41,D_A,D_B$. Define
$ U=T(1+i-k)+j(f-e), quad V=U+(k T+j e)r_5, $
$ F=D_41 (1-g)-h(j(d-e)-k), quad G=D_41+c((d-e)P+f k), $
$ H=(1+d)D_A+e(h j-g P)+f(j+k g), quad J=D_B+a(i-j)Q, $
$ K=(1+d)D_B-(e h+f Q)(i-j). $
Dividing each row below by its corresponding determinant gives the growth vector:

#text(size: 9.5pt)[
#table(columns: 7, stroke: none, inset: 4pt,
  [Support], [1], [2], [3], [4], [5], [6],
  [12], [$(1-a)T$], [$(1+b)T$], [$0$], [$0$], [$r_5 T$], [$U$],
  [14], [$(1-a)T$], [$0$], [$0$], [$0$], [$(r_5+g(1+b))T$], [$U$],
  [28], [$(1-a)T$], [$(1+b-b r_5)T$], [$0$], [$0$], [$0$], [$V$],
  [41], [$0$], [$(1+b)D_41$], [$G$], [$0$], [$F$], [$0$],
  [49], [$0$], [$D_A-b(h j-g P)$], [$(1-c)D_A$], [$H$], [$0$], [$0$],
  [50], [$J$], [$0$], [$(1-c)D_B$], [$K$], [$0$], [$0$])]

Suppose the five-support mixture exists, and scale its weights to $(1,t,v,s,z)$ at $12,28,41,49,50$. Feasibility at 28 gives $r_5>0$. The four strict invasion assumptions give $J,G,H,V>0$. Nonpositive growth in rows 1,3,4,5,6 then forces $a,c>1$, $K,F,U<0$. Set
$ alpha=-U/V, quad beta=r_5 D_41/(-F), quad
  gamma=(a-1)D_B/J, quad eta=(-K)D_A/(H D_B). $
Rows 6,5,1,4 give $t<=alpha$, $v>=beta$, $z<=gamma(1+t)$ and $s<=eta z$. Row 3 requires
$ (G r_5)/(-F)<=(c-1)(1+eta)gamma(1+alpha). $
Clear the positive denominator $(-F)H J V$ and use $V-U=(k T+j e)r_5$ to cancel $r_5>0$. This yields the necessary inequality
$ N=G H J V+(c-1)(a-1)(H D_B-K D_A)(k T+j e)F<=0. $

*An affine reduction.* Write
$ q=e/T>0, quad p=f/T>0, quad delta=p-q, quad I=i-j,
  quad u=k-1-i-j delta, quad v_0=1+c delta. $
The sign $K<0$ implies $I>0$. Also $u=-U/T>0$, and feasibility at 12 gives $v_0=x_3 (12)>0$. The weak invasion assumption at 49 implies
$ M=h j-g P>0, quad b>=b_0=D_A/M. $
Define
$ W=j+k g, quad L=k+j q, quad E=q M+p W, $
$ G_0=P(1-c q)+p(j+c k), quad V_0=1+i-k+j delta+L r_5, $
$ H_0=D_A/c+E, quad K_0=D_B/c-(q h+p Q)I, $
$ F_c=(1-g)P+h(k+j/c), quad F_0=(1-g)p+h q-h/c,
  quad L_0=H_0 D_B-K_0 D_A. $
Substitution gives
$ G=T G_0, quad V=T V_0, quad
  H=(c-1)D_A/c+T H_0, quad K=(c-1)D_B/c+T K_0, $
$ F=F_c+T j F_0, quad N=T^2(N_0+T N_1), $
$ N_0=G_0 J V_0 (c-1)D_A/c+(c-1)(a-1)L_0 L F_c, $
$ N_1=G_0 J V_0 H_0+(c-1)(a-1)L_0 L j F_0. $
Here $H_0>0$, $K_0<0$ and $L_0>0$. Moreover
$ B_0=k-j+j/c=1+I+u+j v_0/c>0, quad F_c=P+M+h B_0>0. $
Thus $N_0>0$. The required $N<=0$ forces $N_1<0$, and $F<0$ forces $F_0<0$. Put $rho=-F_0>0$.

*Positivity at the lower bound.* Let $R_1=D_A-a W>0$, the resident numerator of species 1 at 49. The identities
$ W+k M+I D_A=i R_1, quad W(1+a I)+k M=j R_1 $
give $J=h j R_1/M$ and $L_0=h i R_1 E/M$ at $b=b_0$. Hence
$ N_1 (b_0)=(h j R_1)/M (G_0 V_0 H_0-(c-1)(a-1)i E L rho). $
All factors in the following comparisons are positive:
$ h G_0=c(p F_c+P rho)>c P rho, $
$ V_0=L(h-g)+(1+i+j p)>L(h-g), $
$ P(h-g)=h((a-1)i+1+I)+M>h(a-1)i, quad H_0>E>0. $
Multiplication yields $G_0 V_0 H_0>c(a-1)i L rho H_0>(c-1)(a-1)i L rho E$. Therefore $N_1 (b_0)>0$. This evaluates an affine expression with all other parameters fixed; feasibility of the original root at $b=b_0$ is unnecessary.

*The slope is positive.* The expression $N_1$ is affine in $b$, with slope $g S$, where
$ J_b=1+a I, quad E_2=E+p I D_A, quad
  S=G_0 V_0 H_0 J_b-(c-1)(a-1)j L rho E_2. $
Two exact cancellations give
$ i H_0 J_b-j E_2=i D_A J_b/c+I M(P q-p k), $
$ F_c H_0-rho k M
  =(P D_A+P M+h B_0 D_A)/c+q M(F_c+k h)
    +p(P W+M(j+k)+h B_0 W)>0. $
Every term of the final expression is positive. Also $(h-g)J_b/h>(a-1)I$: use $P(h-g)>h(P-j)$ and
$ (P-j)J_b-P(a-1)I=P-j+I J_b>0. $
The previous positive comparisons, with $c-1<c$ in the subtracted term, now give
$ S>c L(p F_c (h-g)H_0 J_b/h+(a-1)rho(i H_0 J_b-j E_2)) $
$ S>c L p(F_c (h-g)H_0 J_b/h-(a-1)rho I M k) $
$ S>c L p(a-1)I(F_c H_0-rho M k)>0. $
The middle inequality discards $(a-1)rho i D_A J_b/c$ and $(a-1)rho I M P q$, both positive. Therefore $N_1 (b)>=N_1 (b_0)>0$ for $b>=b_0$, contradicting $N_1<0$.

*The two variants.* Support 14 has the same positive residents 3,4 as support 12 and an extra resident 2 with population $1+b$. Species 2 does not affect the resident pair. Removing it preserves growth in rows 1,3,4,6 and decreases growth in row 5 by $g(1+b)>0$. Replace its mixture mass by the same mass on 12, combining the two masses if both were selected. The five weights remain positive, the five required mean inequalities still hold, and all invasion assumptions concern unchanged supports. The contradiction therefore applies to all three selectors. This replacement is algebraic and does not assume that 12 belonged to the original component.

*Verification.* The public exact checker verifies six principal determinants, all 36 resident and growth equations, and 21 further polynomial identities, including denominator clearing, both affine reductions and the positive slope remainder. It uses integer polynomial dictionaries independent of the exploratory symbolic calculations. The proof's positivity implications are the elementary inequalities above. The application guard separately checks all four strict growth signs, the one weak growth sign and the selected support family. These are exact algebraic and written verification; this lemma is not claimed as an end-to-end Lean theorem.

The complete regenerated class has nine roots. Six guarded applications of the lemma, four exact finite sign exclusions, two ordinary chart refutations and nine grouped refutations cover every selected mixture. Every arithmetic formula is independently checked by Z3 and proof-checking cvc5, with the same attracting and repelling controls as in @app-prices. The full coverage proves qualitative permanence of this last eleven-interaction class. Together with @app-eleven, this completes the classification through eleven interactions.
