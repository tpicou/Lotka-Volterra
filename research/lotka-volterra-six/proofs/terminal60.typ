= A terminal community with a retained resident population <app-terminal60>

Use the literal matrix and coefficient convention of @app-averaged-extension, with $a,...,l>0$ and $m,n,p>=0$. Replace the terminal alternatives there by $44,46,60$, retaining the sources $7,15,23$ and fixed faces $27,57$. All masks use the zero-based displayed coordinates. We prove that no saturated mixture supported only on these selected faces gives positive mass to a nonempty source selection, each fixed face, and a nonempty terminal selection. There are 49 such families, of which 28 contain 60 and are new. Together with the earlier theorem, this gives 77 local families.

Let $A,C$ be the physical population averages within the source and terminal groups, and $B_0,D$ the physical equilibria on 27 and 57. Their block masses $alpha,beta,gamma,omega$ are strictly positive. Use the previous notation
$ P=1+b e, quad D_0=P+a c e, quad K=1+i l, quad v=n+f l, quad d_+=d+p l, $
$ Y=x_3(B_0)-1, quad z=x_3(D)-1, quad T=1-x_3(A), quad R=1-x_1(A), $
$ G_B=g_5(B_0), quad G_D=g_2(D), quad E_B=-g_2(B_0), quad U_A=-g_5(A), $
$ G_A=g_4(A), quad V_C=-g_4(C), quad G_C=g_1(C), quad I_D=-g_1(D). $
The source and fixed-face arguments are unchanged: $Y,z>0$, $G_B>0$, $G_D>a e$, and saturated rows 5 and 2 force $U_A,E_B>0$. Rows 3 and 0 give $g_3(A)<=0$ and $g_0(C)<=0$. The source identities then give
$ T>0, quad 0<R<1, quad l T>1, quad d P T<D_0 R, quad h-g R>=i+T, $
$ G_A>0, quad (a j+m)E_B<a e G_A. $
Row 4 therefore gives $V_C>0$. These statements use the same physical source and fixed faces as before; they do not assume either terminal product comparison.

== First comparison with a population difference

Write $y_60=x_3(60)-1$. The actual resident equations give
$ (K+h k)y_60=g+h(m-j), quad x_4(60)=1-j+m-k y_60. $
For face 57, put $W_57=x_4(D)=1+j(a+b)+m-k z$. Subtraction yields
$ (K+h k)(z-y_60)=h j(1+a+b)>0, $
$ (K+h k)(W_57-x_4(60))=K j(1+a+b)>0. $
At 44 and 46 coordinate $x_4$ is zero. Consequently every allowed terminal average satisfies $W=W_57-x_4(C)>0$. Put $delta=z-(x_3(C)-1)$, $X=x_2(C)>0$, $C_1=x_1(C)$ and $Delta_0=x_0(D)-x_0(C)$. Subtracting the resident equations gives
$ K delta=g C_1+h W>0, $
$ G_D=X+e Delta_0+v delta, quad V_C=j Delta_0+m C_1-k delta-W. $
Only face 46 has a nonzero coordinate $x_1$. Its deficit $q_46=1-x_1(46)$ satisfies
$ (K+g(c v+d_+))q_46=h(c v+d_+)+K c e>0. $
Thus $0<=C_1<1$. The exact compensated identity is
$ (a j+m)G_D-a e V_C
 =a(j X+(j v+e k)delta+e W)+m(G_D-a e C_1)>0. $
Combined with the source comparison, this proves $E_B V_C<G_A G_D$. Retaining $W_57-x_4(C)$ is essential when the terminal average contains face 60; replacing it by $W_57$ would lose the actual resident contribution.

== The missing second comparison

Every allowed terminal has $x_0=0$. Set $q=1-x_1(C)>0$ and $y=x_3(C)-1$. The literal equations give
$ g_0(C)=P+a q-b v y, $
$ b G_C+c g_0(C)=(b+a c)q+c+b d_+ y. $
Since $g_0(C)<=0$, the first identity implies $y>0$, and the second implies $G_C>0$. Only at this point does saturated row 1 force $I_D>0$. Since $I_D=c-1-d_+ z$, it follows that $c>1$.

The positive face-27 loss has the actual expression
$ E_B=f-1-e(x_0(B_0)-1)-n Y. $
Physicality gives $x_0(B_0)>0$, while $n Y>=0$. Hence $e+f>1$. Set
$ H=c v+d_+=c n+d+l(c f+p), quad E=c(e+f)+p-R>0. $
The face-46 deficit has the exact positive-remainder decomposition
$ (K+g H)(q_46-R)
 &=(h-g R-i-T)H+i(c n+d+l E) \
 &quad +T(c n+d)+(l T-1)(c f+p)+E>0. $
All signs used here were established before this comparison. In particular $E>0$ follows from $c>1$, $e+f>1$, $p>=0$ and $R<1$. Therefore $q_46>R$ without a restriction such as $R<=c e$. At 44 and 60 the deficit is one, also greater than $R$, so the terminal average satisfies $q>R$.

The second resident identity now gives
$ b G_C>(b+a c)q>(b+a c)R. $
Since $(b+a c)P-b D_0=a c>0$ and $d P T<D_0 R$, this implies $G_C>d T$. The unchanged physical-27 comparison, together with $T G_B-U_A Y=T+Y>0$, gives $U_A I_D<G_B G_C$. Finally the four saturated rows imply
$ G_A alpha<=V_C gamma, quad G_B beta<=U_A alpha, $
$ G_C gamma<=I_D omega, quad G_D omega<=E_B beta. $
Multiplying and canceling the positive masses contradicts the two strict product comparisons. This proves the local exclusion, including all optional-zero coefficient boundaries. $square$

== Two complete class certificates

For $m>0$, $p=0$ and either $n=0$ or $n>0$, the canonical keys are #raw("4e5509a20:65100800") and #raw("6e5509a20:65100800"). Both use the displayed-to-canonical permutation $(2,4,3,5,0,1)$. In particular displayed face 60 is canonical face 43. Fresh enumeration gives six roots for each class. The new theorem covers their remaining terminal-60 selections; the earlier theorem covers the other selections. Across both classes there are 24 guarded local applications and twelve grouped exhaustion queries, one grouped query per root, giving 36 obligations. The twelve arithmetic queries are independently refuted by Z3 and proof-checking cvc5. Coverage includes all positive-mass selections, including those omitting a fixed block, rather than only the full root support.

The guard verifies the exact two sign keys, the coefficient zero pattern, the species permutation, a valid one of the 77 families, and strict resident positivity for every selected face. Independent checks reconstruct 117 exact local identities, 34 resident-numerator identities and all nine selected-face determinant signs. The guard accepts 154 minimal valid applications across the two keys and rejects 5,376 malformed controls. The usual boundary-component argument then gives qualitative permanence for both classes. Original positive-equilibrium normalization retains a positive speed in each growth row; division by that common row factor preserves the mixture inequalities and does not assert a conjugacy of trajectories under independent row scaling.

The Lean module #raw("AveragedTerminal60") verifies the conditional scalar compositions used above. Literal matrix binding, the complete finite certificates and the general boundary-component implication retain their written and exact-computation verification scope. Separately, the completed Profile A formalization proves unconditional permanence for every original-coefficient realization with a positive equilibrium, together with global positive solution existence and uniqueness. That distinct end-to-end result does not change the stated verification scope of the terminal-60 class certificates. The two further $p>0$ applications are recorded in @app-post-profile-a.
