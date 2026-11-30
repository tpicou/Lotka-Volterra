= Three further five-support extensions <app-three-five>

The threshold-and-slope argument of @app-five settles three more twelve-interaction classes. In each displayed coordinate system assume a positive full equilibrium, positive resident equilibria on $12,28,41,49,50$, and
$ lambda_1 (50)>0, quad lambda_3 (41)>0, quad lambda_4 (49)>0,
  quad lambda_6 (28)>0, quad lambda_2 (49)<=0. $
All magnitudes are positive. The conclusion is the impossibility of a positive mixture with nonpositive mean growth in rows 1,3,4,5,6; it also covers replacing 12 by 14 or including both. Each application checks these hypotheses separately, including the weak equality case. We retain the notation and normalized equilibrium $bold(1)$ of @app-five unless explicitly changed.

== Positive input from species 3 to species 6

For #raw("66a928420:602008020"), add $B_(6 3)=ell$ and put $j'=j+ell$, $j^star=j+c ell$. Faces 12,14,28 retain their residents. At 49 and 50 replace $j$ by $j'$ in the resident formulas. At 41 replace $j(d-e)-k$ by $j(d-e)-k-ell$ and $f k$ by $f(k+ell)$. The six positive determinants are unchanged. The growth numerators become
$ U=T(1+i-k)+j^star (f-e), quad V=U+(k T+j^star e)r_5, $
$ F=D_41 (1-g)-h(j(d-e)-k-ell), quad G=D_41+c((d-e)P+f(k+ell)), $
$ H=(1+d)D_A+e(h j'-g P)+f(j'+k g), $
$ J=D_B+a(i-j')Q, quad K=(1+d)D_B-(e h+f Q)(i-j'). $
Weight elimination gives the same $N<=0$, with $k T+j e$ replaced by $k T+j^star e$. Set $I=i-j'>0$, $M=h j'-g P>0$, $W=j'+k g$, $L=k+j^star q$ and $E=q M+p W$. The weak growth sign gives $b>=D_A/M$. Use the base formulas for $H_0,K_0,F_0,L_0$, and replace
$ G_0=P(1-c q)+p(j+c(k+ell)), quad
  V_0=1+i-k+j^star (p-q)+L r_5, quad F_c=(1-g)P+h(k+ell+j/c). $
The identity $N=T^2(N_0+T N_1)$ still holds with the original factor $j F_0$ in $N_1$. Put $u=-U/T>0$ and $v_0=x_3 (12)=1+c(p-q)>0$. Then
$ B_0=k-j+j/c=1+I+u+j^star v_0/c>0, quad F_c=P+M+h B_0>0. $
As before $H_0,L_0,N_0>0$, so saturation forces $N_1<0$ and $rho=-F_0>0$.

With $R_1=D_A-a W>0$, threshold evaluation gives
$ N_1 (b_0)=(h j' R_1)/M
  (G_0 V_0 H_0-(c-1)(a-1)i E L(j/j')rho)>0. $
Indeed $j/j'<=1$, while the four comparisons in @app-five remain valid: $h G_0=c(p F_c+P rho)$, $V_0=L(h-g)+1+i+j^star p>L(h-g)$, $P(h-g)>h(a-1)i$ and $H_0>E>0$. For the slope, put $J_b=1+a I$ and $E_2=E+p I D_A$. Replacing $j$ by the larger $j'$ in its negative term gives a lower bound. The cancellation and positive remainder from @app-five are unchanged with $j'$ in place of $j$ and this $B_0$; also $P-j'=1+(a-1)i+I>0$. Thus that lower bound is strictly positive, proving $N_1 (b)>=N_1 (b_0)>0$.

== Negative input from species 1 to species 4

Add $B_(4 1)=-ell$ to the base matrix. The old species map to canonical species $(3,1,2,4,5,6)$, giving #raw("7298a8210:601028200"); the canonical selectors are $(10,26,44,49,52)$, $(11,26,44,49,52)$ and their union. Put $f'=f+a ell$. At 12,14,28 replace $f$ by $f+ell$ in the residents; at 41 replace $f$ by $f'$, including $D_41=P+j f'$. Faces 49,50 and the other determinants are unchanged. In $F,G,H$ replace $f$ by $f'$; $J$ is unchanged, while
$ U=T(1+i-k)+j(f-e+ell), quad V=U+(k T+j e)r_5, quad
  K=(1+d+ell)D_B-(e h+f Q)(i-j). $
Take $eta=ell/T$, $p=(f+a ell)/T>a eta$, $q=e/T$ and $delta=p-q-(a-1)eta$. Keep $I=i-j$, $M=h j-g P$, $W,L,E$ and the base transformed formulas at this new $p$, except
$ V_0=1+i-k+j delta+L r_5, quad K_0=D_B/c-(q h+p Q)I+eta J. $
The affine reduction is unchanged. Here $I,M>0$, $b>=D_A/M$, $u=-U/T>0$ and $v_0=1+c delta>0$; consequently $B_0=1+I+u+j v_0/c>0$ and $F_c=P+M+h B_0>0$. As before $N_0>0$, $N_1<0$ and $rho=-F_0>0$. The required comparison survives because
$ V_0=L(h-g)+1+i+j(p-(a-1)eta)>L(h-g), quad
  p-(a-1)eta=(f+ell)/T>0. $
At $b_0=D_A/M$ the threshold bracket is
$ N_1 (b_0)=(h j R_1)/M
  (G_0 V_0 H_0-(c-1)(a-1)(i E-eta j D_A)L rho). $
It exceeds the positive base bracket. Likewise the slope divided by $g$ is
$ S=G_0 V_0 H_0 J_b-(c-1)(a-1)j L rho(E_2-eta J_b D_A), $
which exceeds the base slope. All its positive-remainder identities still hold, so again $N_1 (b)>=N_1 (b_0)>0$, a contradiction.

== Moving one positive input and adding one negative input

For #raw("6e2918420:682008020"), replace the base entry $B_(4 5)=e$ by $0$, set $B_(5 3)=e$, and add $B_(2 6)=-ell$. Thus $r_4=1+d+f$, $r_5=1-g-e+h$ and $r_2=1+b+ell$. Put
$ s=g+e, quad h'=h+g ell, quad I=i-j, quad
  W=j+k s, quad M=h j-s P, quad D_B=Q+k h', $
$ R=T(1-g+h)+e c f, quad U=T(1+i-k)+j f, quad V=U+k R, $
$ F=D_41 (1-s)-h(j d-k), quad G=D_41+c(d P+f k), $
$ H=(1+d)D_A+f W, quad Z=Q I-k e, quad J=D_B+a Z, quad K=(1+d)D_B-f Z. $
The positive face determinants remain $T,T,T,D_41,D_A,D_B$. The residents on 12 have numerators $T+c f,T+f$; 14 adds species 2 with population $1+b+ell$, and 28 adds species 5 with numerator $R$. On 41 the base residents have $e=0$. On 49 they have $g=s$. The resident numerators on 50 are $D_B+(b+k ell)e+(b h-ell)I$, $D_B-e-h'I$ and $D_B+Z$.

The five-row growth table of @app-five now has $R/T$ at row 5 of face 12 and the displayed $U,V,F,G,H,J,K$ in their former positions. Feasibility gives $R>0$, and the same weight bounds force $a,c>1$, $F,K,U<0$ and
$ N=G H J V+(c-1)(a-1)(H D_B-K D_A)k T F<=0. $
The weak sign at 49 has numerator $D_A-b M+ell W$, hence $M>0$ and $b>=b_0=(D_A+ell W)/M$. With $p=f/T$ define
$ G_0=P+p(j+c k), quad V_0=1+i-k+j p+k(1-g+h+e c p), $
$ H_0=D_A/c+p W, quad K_0=D_B/c-p Z, quad
  F_c=(1-s)P+h(k+j/c), quad F_0=(1-s)p-h/c. $
Use $L=k$ and $L_0=H_0 D_B-K_0 D_A$ in the base affine reduction. Since $K<0$ gives $Z>0$ and $I>0$, one has $u=-U/T>0$, $B_0=1+I+u+j p+j/c>0$ and $F_c=P+M+h B_0>0$. Thus $N_0>0$, $N_1<0$ and $rho=-F_0>0$ once more.

Set $R_1=D_A-a W>0$ and
$ B_star=h'j-e P=M+g(P+ell j)>0, quad
  C_star=h'W-e D_A=M+g(D_A+ell W)>0. $
At $b_0$, $Q=C_star/M$, $J=B_star R_1/M$, $L_0=p i R_1 C_star/M$, and $j C_star-W B_star=-e k M<0$. Therefore
$ N_1 (b_0)=(B_star R_1)/M
  (G_0 V_0 H_0-(c-1)(a-1)i k p rho(j C_star/B_star))>0. $
The strict bracket follows from $j C_star/B_star<W$, $H_0>p W$, $h G_0=c(p F_c+P rho)$ and $P(h-s)>h(a-1)i$, together with
$ V_0-k(h-s)=1+i+j p+k e(1+c p)>0. $
The slope is $g S$, where $S$ is exactly the base slope expression with $q=0$, $L=k$, $E=p W$ and $g$ replaced by $s$ inside $M,W,F_c,F_0$. Its cancellation and positive-remainder identities are unchanged. The stronger displayed bound on $V_0$ gives the same strict slope chain, so $N_1 (b)>=N_1 (b_0)>0$.

There is also a root exclusion independent of weights. Feasibility at 49 gives $0<W<D_A$. Its weak growth sign and the identity $(b h-ell)W-b s D_A=b M-ell W$ imply
$ (b h-ell)W>=(Q+b e)D_A, quad b h-ell>Q. $
But the species-2 numerator on face 30, with positive determinant $T Q$, is $T(Q+ell-b h)-b e c f$; its positivity forces $b h-ell<Q$. The checker uses this contradiction only when both 30 and 49 are physically feasible and the weak sign is verified.

*Variants and verification.* In all three cases removing species 2 from 14 preserves rows 1,3,4,6 and decreases row 5 by $g x_2 (14)>0$; combine masses if 12 was also selected. This proves the stated variants. The exact polynomial checkers verify every changed face formula and identity. An independent matrix-inversion audit verifies 19 determinants, 55 resident coordinates, 114 growth equations and 55 further identities. Complete coverage uses 35 regenerated roots and 84 obligations: 48 arithmetic refutations checked by both Z3 and proof-checking cvc5, 32 guarded analytic exclusions, and four finite sign exclusions. Lean verifies the generic weight-elimination and incompatible-face inequalities in #raw("FiveSupportReduction"). The pattern-specific identities, strict positivity arguments and ecological application are verified by the exact computations and written proofs above; they are not claimed as an end-to-end Lean formalization.
