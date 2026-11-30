= Correlated rectangles with nested boundary communities <app-correlated-rectangles>

The twelve-interaction pattern #raw("464198a30:20190020") is settled by two related boundary-mixture arguments. Normalize a positive full equilibrium to $bold(1)$ and each diagonal coefficient to $-1$ by positive coordinate and growth-row scalings. These preserve the mixture inequalities. Species indices and support masks below are zero based. Every occupied support has a positive resident equilibrium, and every mixture weight is strictly positive.

== A source and a terminal may both be nested

#block(width: 100%, breakable: false)[
In the first coordinates the matrix is
$ B=mat(-1,0,a,0,b,0;
  0,-1,0,c,-d,n;
  -e,0,-1,0,0,0;
  0,-f,g,-1,0,-h;
  -i,j,0,0,-1,0;
  0,0,0,l,0,-1), quad r=-B bold(1), $
]
#block(width: 100%, breakable: false)[
where all twelve named coefficients are positive. The case-to-displayed permutation is $(5,2,4,0,1,3)$. Write
$ A=1+a e, quad L=1+b i, quad M=A+b i, quad B_0=b e,
  quad K=a i, quad H=1+h l, quad C_*=c+n l. $
]

There are two terminal alternatives. The first uses $7,27,45,56$, optionally adding either or both of $23,60$. The second uses $7,27,45,57$. The required strict gains are those at rows $4,5,1,2$ of the four respective supports. Always require $g_3 (7)<=0$. With terminal $56$, also require $g_0 (56)<=0$; if $60$ is occupied, require $g_0 (60)>0$. These are explicit guards, not genericity assumptions.

For reference the canonical support families and guards are
#table(columns: (1.65fr, 2.1fr, 1.5fr), align: (left,left,left),
 table.header([Canonical families], [Strict guards $(i,S)$], [Weak guards]),
 [$(26,37,43,60)$ with optional $30,39$],
 [$(2,26),(0,60),(4,43),(1,37)$; also $(3,39)$ when $39$ is occupied],
 [$(5,26),(3,37)$],
 [$(26,43,45,60)$],
 [$(2,26),(0,60),(4,43),(1,45)$],
 [$(5,26)$])
Only the exact stated families are used. A result for a smaller family is never applied merely because that family is contained in a selected one.

#block(width: 100%, breakable: false)[
Put $t=x_1 (27)-1$ and $Z=x_3 (27)-1$. Solving the resident equations gives the cycle quantities
$ G_A=M/A+j(d-c-n), quad U_A=l-1, \
 E_B=(B_0 j t-M)/L, quad G_B=1+l Z, \
 G_C=H(1+d)+C_*(f+g B_0/A), quad V_C=j-M/A, \
 G_v=(M+B_0 j)/L, quad
 I_v=(d(K-j)/L-1)H-C_*(f-g). $
]
#block(width: 100%, breakable: false)[
Here $G_C/H$ is the growth rate of species $1$ at $45$, and $G_v,I_v/H$ are the gain and loss expressions for terminal $57$. No positivity of a virtual equilibrium will be assumed when $57$ is unoccupied. The source weak rate is
$ g_3 (7)=1+h-f(d-c-n)+g B_0/A. $
]
#block(width: 100%, breakable: false)[
The resident equations at $27$ also give
$ Z=(t+n)/c+d K/(L c)+d j t/(L c), quad h=Z+g+f t. $
]

#block(width: 100%, breakable: false)[
A hypothetical saturated mixture forces the losses $U_A,E_B,V_C$ to be positive. Thus $l>1$, $t>M/(B_0 j)>0$, $j>M/A>1$, and $j t>a/b$. The displayed formula implies $Z>0$, hence $h>g$. Substituting $h=Z+g+f t$ in the weak guard gives
$ f(d-c-n-t)>=1+Z+g(1+B_0/A)>0. $
]
#block(width: 100%, breakable: false)[
Consequently
$ delta=d-c-n-t>0. $
]
These deductions remain valid after the source and terminal compressions below: row $5$ has the same loss at $7$ and $23$, while the two effective expanding rates remain strictly positive.

=== Compressing terminals $56$ and $60$

#block(width: 100%, breakable: false)[
Set $Delta=a+b j-L>=0$. At $56$ the exact quantities are
$ G_D=1+e, quad
 I_D=[d(i-j)-1]H-C_*(f-g), quad g_0 (56)=-Delta. $
]
#block(width: 100%, breakable: false)[
Inserting species $2$ gives the actual face $60$:
$ x_2 (60)=G_D, quad x_4 (60)=x_4 (56), \
 x_3 (60)=x_3 (56)+g G_D/H, quad
 x_5 (60)=x_5 (56)+l g G_D/H. $
]
#block(width: 100%, breakable: false)[
Therefore
$ g_0 (60)=-Delta+a G_D=M-b j, \
 -H g_1 (60)=I_D-C_* g G_D. $
]

#block(width: 100%, breakable: false)[
Let $mu$ be the fraction of the combined terminal weight at $60$. If $60$ is absent put $mu=0$. Otherwise the row-$0$ mean inequality and the strict $g_0 (60)$ guard give
$ 0<=mu<=Delta/(a G_D)<1. $
]
#block(width: 100%, breakable: false)[
The effective gain and loss are
$ G_e=G_D (1-mu), quad I_e=I_D-C_* g G_D mu. $
]
#block(width: 100%, breakable: false)[
The mean row-$1$ inequality forces $I_e>0$, and therefore $I_D>0$. The algebraic expressions at $57$ satisfy
$ G_v=(M+B_0 j)/L>0, quad I_v=I_D+d i Delta H/L>0. $
]

#block(width: 100%, breakable: false)[
At $mu=0$,
$ G_D I_v-G_v I_D=Delta Lambda/L, \
 Lambda=[d i+e d j+e]H+e C_*(f-g)>0. $
]
#block(width: 100%, breakable: false)[
For completeness its strict sign follows from
$ l Lambda=l d i H+e[Q H+l C_* f+C_*(H-l g)], \
 Q=l(d j+1)-c-n l
   =l d(j-1)+l(d-c-n)+c(l-1)+l>0, \
 H-l g=1+l(h-g)>0. $
]
#block(width: 100%, breakable: false)[
At the other allowed endpoint an exact identity gives
$ a L(G_e I_v-G_v I_e)
 =Delta[(d j A+M)H+C_*(M f+g B_0 j)]>=0. $
]
#block(width: 100%, breakable: false)[
The cross-product is affine in $mu$, so
$ G_e/I_e>=G_v/I_v $
]
throughout the permitted interval. If $Delta=0$ and $60$ has positive mass, row $0$ already gives a contradiction. For actual terminal $57$ use $G_e=G_v,I_e=I_v$ directly; no $Delta$ guard is then imposed.

=== Compressing sources $7$ and $23$

#block(width: 100%, breakable: false)[
Define
$ D_theta=M/A+j d, quad theta=G_A/D_theta, \
 V=f d-g B_0/A, quad
 w=f(d-c-n)-1-h-g B_0/A>=0, \
 P_E=(c+n)f M/A+j(c+n)g B_0/A+D_theta (1+h)>0. $
]
#block(width: 100%, breakable: false)[
The actual determinant at $23$ is $M+A j d>0$. Its resident coordinate and two nonresident rates give
$ x_4 (23)=theta, quad
 g_3 (23)=-w+theta V=P_E/D_theta>0, quad
 g_5 (23)=-U_A. $
]
Since $G_A>0$ and $D_theta-G_A=j(c+n)>0$, we have $0<theta<1$; the displayed positive rate also gives $V>0$.

#block(width: 100%, breakable: false)[
Let $lambda$ be the fraction of the combined source weight at $23$, taking $lambda=0$ if it is absent. The row-$3$ inequality implies
$ 0<=lambda<=w/(theta V)<1. $
]
#block(width: 100%, breakable: false)[
The effective source terms are $G_s=G_A (1-lambda)$ and the unchanged loss $U_A$. If $w=0$, a positive weight at $23$ is already excluded. At the upper endpoint,
$ G_s=P_E/V. $
]

#block(width: 100%, breakable: false)[
The four mean rows require
$ G_s G_e G_B G_C<=U_A E_B V_C I_e. $
]
#block(width: 100%, breakable: false)[
The source gap against $G_v,I_v$ decreases with $lambda$, because its only varying term is the positive multiple $G_A (1-lambda)G_v G_B G_C$. It therefore suffices to prove the endpoint inequality
$ F=P_E G_v G_B G_C-U_A V E_B V_C I_v>0. $ <eq-rectangle-source-endpoint>
]

=== Complete positive certificate for the source endpoint

#block(width: 100%, breakable: false)[
Use the actual positive losses $nu=V_C$, $omega=E_B$ and put
$ u=a/b>0, quad q=b i>0, quad l=1+l_0, \
 A=1+B_0 u, quad L=1+q, quad M=A+q, \
 J=M+A nu, quad T=A(M+L omega), quad D_t=B_0 J, \
 j=J/A, quad t=T/D_t, quad d=c+n+delta+t, \
 Z=(t+n)/c+d(A+omega)/(B_0 c), quad h=Z+g+f t. $
]
These are identities for the actual parameters; no additional feasibility constraint is introduced.

#block(width: 100%, breakable: false)[
For the following clearing construction write $B=B_0$ and define
$ D_n=(c+n+delta)D_t+T, quad D=B D_t c, \
 Z_n=B T+n B D_t+D_n (A+omega), \
 h_n=Z_n+g D+f T B c, quad C_*=c+n(1+l_0), \
 P_n=(c+n)f M A D_t D+J(c+n)g B D_t D
       +(M D_t+J D_n)A(D+h_n), \
 G_n=A M+B J, quad H_n=D+h_n (1+l_0), \
 B_n=D+(1+l_0)Z_n, \
 C_n=A H_n (D_t+D_n)+C_*(f A+g B)D D_t, \
 I_0=D_n (A u q-J)-A D_t L, \
 I_n=I_0 H_n-C_*(f-g)A D_t L D, \
 U_n=l_0 (f D_n A-g B D_t)D. $
]
#block(width: 100%, breakable: false)[
The factor denominators are
$ P_E=P_n/(A^2 D_t D), quad G_v=G_n/(A L), quad G_B=B_n/D, \
 G_C=C_n/(D D_t A), quad I_v=I_n/(A D_t L D), quad
 U_A V=U_n/(A D_t D). $
]
#block(width: 100%, breakable: false)[
Consequently
$ A^4 L D_t^2 D^3 F
 =P_n G_n B_n C_n-U_n omega nu I_n A^2 D. $
]
#block(width: 100%, breakable: false)[
In the ordered positive variables
$ (c,delta,g,f,B,u,q,nu,omega,n,l_0) $
]
the right side has exactly 3,100,926 nonzero coefficients, all strictly positive integers. Its complete coefficient list is independently regenerated by two exact arithmetic engines. There is no omitted remainder. The positive denominator proves $F>0$.

Thus $G_s G_v G_B G_C>U_A E_B V_C I_v$. The terminal comparison gives the same strict inequality with $G_e,I_e$, contradicting the actual mean-row product. Both weak-rate equality boundaries are covered, and the argument includes the simultaneous insertion of $23$ and $60$.

== A shared comparison for the remaining four- and five-community cores

#block(width: 100%, breakable: false)[
A second permutation, $(1,4,2,3,5,0)$ for the settled pattern, yields the following more general matrix:
$ B=mat(-1,-a,0,-mu,b,-c;
 d,-1,0,eta,0,0;
 0,0,-1,-f,0,g;
 0,0,h,-1,i,0;
 0,0,0,-j,-1,0;
 k,epsilon,-l,0,0,-1), quad r=-B bold(1). $
]
Here $a,b,c,d,f,g,h,i,j,k,l>0$ and $eta,epsilon,mu>=0$. The settled pattern has $epsilon>0$ and $eta=mu=0$. The other two single optional-input specializations also give verified local exclusions for #raw("1c9528c10:180408010") and #raw("589528c10:580408010"); no complete-class conclusion for those two patterns is asserted here.

Use actual supports $A=7,B=27,C=45,D=57$, optionally adding $Y=23$. Require the four strict gains at rows $4,5,1,2$, respectively, and the weak guard $g_3 (A)<=0$. For the settled case these are canonical families $(37,43,58,60)$ and $(37,39,43,58,60)$, with strict guards $(1,37),(4,43),(0,60),(2,58)$ and weak guard $(3,37)$.

#block(width: 100%, breakable: false)[
Set
$ P=1+i j, quad D_0=1+c k, quad D_1=1+a d,
 quad H=h/P, quad y=1-H, quad W=1+j H, \
 x=1+f-g=x_2 (A)>0, quad x_C=1+U=x_2 (C), \
 z=x_3 (C)=1-i+h U, quad Z=z-1=h U-i. $
]
The resident coordinates at $B,D$ obey $x_3=y>0,x_4=W$, so $0<H<1$.

#block(width: 100%, breakable: false)[
Write $a_v=a-mu Z$. The actual $C,D$ face equations give
$ x_0 (C)=1+[a_v-b+c epsilon+c l U]/D_0, \
 x_5 (C)=1+[k(a_v-b)-epsilon-l U]/D_0, \
 x_0 (D)=1+[a+(mu+b j)H+c(epsilon-l)]/D_0, \
 x_5 (D)=1+[l-epsilon+k(a+(mu+b j)H)]/D_0. $
]
#block(width: 100%, breakable: false)[
Put
$ K=(k+d epsilon)/D_1>0, quad
 E=mu+eta(a k-epsilon)/(k+d epsilon), \
 C_a=c-b+E, quad C_b=c+b j H+E H. $
]
#block(width: 100%, breakable: false)[
The four cycle pairs are
$ G_A=1+j, quad U_A=l(x-1)-1-K C_a, \
 E_B=f y-x, quad G_B=1+l+K C_b, \
 G_C=1+d(x_0 (C)-1)+eta Z, quad V_C=j z-1-j, \
 G_D=x-f y+g x_5 (D), quad I_D=-1-d(x_0 (D)-1)+eta H. $
]
Also $g_3 (A)=1-i+h(x-1)<=0$.

#block(width: 100%, breakable: false)[
For the four-community core, saturation forces all four losses positive and
$ G_A G_D G_C G_B<=V_C E_B I_D U_A. $
]
#block(width: 100%, breakable: false)[
For $nu=V_C>0$,
$ Z=(1+nu)/j>0, quad U=(P+nu)/(j h)>0, quad U j H>1. $
]
#block(width: 100%, breakable: false)[
The actual row-$2$ equation at $C$ is
$ g[k(a_v-b)-epsilon]=D_0 (U+f Z)+g l U>0. $
]
#block(width: 100%, breakable: false)[
Hence $a_v>b$, $a k>epsilon$, and $E>=0$. The weak guard gives
$ h(x_C-x)>=1+Z>0. $
]
#block(width: 100%, breakable: false)[
The remaining face equations yield
$ G_D=x_C+f(z-y)+g[l x_C+k b W+k mu(Z+H)]/D_0. $
]
#block(width: 100%, breakable: false)[
In particular $G_D>f(1+nu)/j$. Since $E_B<f y<f$,
$ (1+j)G_D>nu E_B. $
]

#block(width: 100%, breakable: false)[
It remains to prove $G_C G_B>I_D U_A$. Define algebraic quantities
$ G_v=1+d[a_v-b+c epsilon+c l U]/D_0, \
 I_v=-1+d[c(l-epsilon)-a_v-b j H]/D_0, \
 R=d mu(Z+H)/D_0>=0. $
]
Then $G_C=G_v+eta Z$ and $I_D=I_v-R+eta H$; no sign is assumed for $I_v$.

#block(width: 100%, breakable: false)[
Let $C_a^0=c-b$, $C_b^0=c+b j H$. We first show $S=G_C C_b+I_D C_a>0$. If $c>=b$, this follows directly from the positive actual rates and $E>=0$. If $c<b$, then $a_v>b>c$ and
$ D_0 (G_v C_b^0+I_v C_a^0)
 =b W[D_0+d(a_v-c+c epsilon)]
  +d c l[x_C c+b(U j H-1)]>0. $
]
#block(width: 100%, breakable: false)[
Furthermore
$ Z C_b^0+H C_a^0=c(Z+H)+b H nu>0. $
]
#block(width: 100%, breakable: false)[
Therefore
$ S=G_v C_b^0+I_v C_a^0
   +eta(Z C_b^0+H C_a^0)-R C_a^0
   +E(H G_C+I_D)>0. $
]

#block(width: 100%, breakable: false)[
Expand
$ G_C G_B-I_D U_A
 =G_C (1+l)+I_D [1-l(x-1)]+K S. $
]
#block(width: 100%, breakable: false)[
For $x<=1$ this is strictly positive. For $x>1$, exact expansion gives
$ D_0[G_v-I_v (x-1)]
 =D_0 x+d[a_v x-b+b(x-1)j H+c epsilon x+c l(x_C-x)]>0. $
]
#block(width: 100%, breakable: false)[
The weak guard also implies
$ P[Z-H(x-1)]>=P Z-i+1=1+nu i+(1+nu)/j>0. $
]
#block(width: 100%, breakable: false)[
Thus
$ G_C-I_D (x-1)
 =G_v-I_v (x-1)+R(x-1)+eta[Z-H(x-1)]>0. $
]
The first two terms of the expanded gap exceed $I_D x>0$. This proves the desired two-row comparison in every branch, including $c=b$ and $x=1$, and contradicts the product inequality.

=== The optional source $23$

#block(width: 100%, breakable: false)[
At $Y=23$ the actual equations give
$ x_2 (Y)=x, quad x_4 (Y)=1+j, \
 g_3 (Y)=P+h(x-1)>0, quad
 g_5 (Y)=-U_A+K b(1+j). $
]
#block(width: 100%, breakable: false)[
The positive sign follows from $P-h>0$ and $x>0$. Merge $A,Y$ weights, with $Y$ fraction $lambda$. For $w=i-1-h(x-1)>=0$, row $3$ gives
$ 0<=lambda<=w/[i(1+j)]<1. $
]
#block(width: 100%, breakable: false)[
The effective source terms satisfy
$ G_s=(1+j)(1-lambda)>=(P+h(x-1))/i>P y/i, \
 U_s=U_A-K b(1+j)lambda<=U_A. $
]
#block(width: 100%, breakable: false)[
Saturation forces $U_s>0$, so the preceding deductions still apply. Since $P(1+nu)>i j nu$ and $E_B<f y$,
$ G_s G_D>nu E_B, quad
 G_C G_B>I_D U_A>=I_D U_s. $
]
This contradicts the product inequality for the actual merged weights. If $w=0$, a positive mass at $Y$ is excluded directly.

== Coverage and verification boundary

For #raw("464198a30:20190020"), fresh enumeration has four roots. Complete coverage uses thirteen obligations: seven guarded analytic exclusions, four grouped arithmetic refutations, and two finite-rule exclusions. Every arithmetic formula is regenerated and hash-bound; Z3 and proof-checking cvc5 both return UNSAT. The three priced-mixture controls also pass.

The new algebra includes 87 face and comparison identities replayed independently with integer-polynomial and SymPy backends, a separate transfer audit, and thirteen independent denominator/parameter checks. All 3,100,926 positive endpoint coefficients are regenerated independently and matched by a pinned digest. The dispatcher requires the exact key, exact selected family, every physical/Cramer fact and every stated growth guard, and performs cached exact verification before accepting an exclusion. Malformed and missing-guard fixtures are rejected.

The sign deductions and weight reductions above are written proofs supported by exact arithmetic. They are not claimed as new end-to-end Lean formalizations of the case or its dynamical permanence bridge.

