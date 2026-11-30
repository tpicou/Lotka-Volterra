= Nested sources and population compensation <app-nested-populations>

Four twelve-interaction patterns admit one common local exclusion. Normalize a positive full equilibrium to $bold(1)$ and each diagonal growth coefficient to $-1$ by positive coordinate and growth-row scalings. These preserve the algebraic mixture inequalities; no common change of time is asserted. In zero-based displayed coordinates write
$ B=mat(-1,a,0,b,0,ell;
  -c,-1,0,0,0,0;
  -d,e,-1,-f,0,0;
  -g,0,h,-1,-i,-m;
  0,0,0,j,-1,-k;
  0,0,0,0,l,-1), quad r=-B bold(1). $
Here $a,b,c,f,g,h,i,j,k,l>0$ and $d,e,ell,m>=0$. The four specializations and their displayed-to-canonical permutations are
#table(columns: (1.8fr, 0.85fr, 1.2fr), align: center,
 table.header([Canonical key], [Zero coefficients], [Permutation]),
 raw("662918460:62808000"), $d,m$, $(4,1,0,5,3,2)$,
 raw("6a3918810:a3808000"), $e,m$, $(4,0,1,5,3,2)$,
 raw("6a3928810:a3828000"), $e,ell$, $(4,0,1,5,3,2)$,
 raw("6a6852808:a6800008"), $ell,m$, $(4,2,1,5,3,0)$)
All other named coefficients in each specialization are positive. The algebra below also covers simultaneous zeros among the four optional coefficients.

*Local assertion.* Every occupied support has a positive resident equilibrium. The occupied family contains $13,28$, a nonempty subset of $56,58$, and a nonempty subset of $3,7,11$ containing $3$ or $11$. Among families of at most six supports there are seventeen possibilities. None admits positive weights with nonpositive mean growth in every row. No additional root-specific growth-sign guard is assumed.

== Face coordinates and the growth dictionary

Put
$ q=g+h d, quad L=1+h f, quad D_0=1+a c, quad D_1=L+b q, \
 D_2=L+i j, quad D_3=1+i j+k l+j m l, quad D_11=D_0+b g, \
 B_3=1+k l, quad I=1+c, quad k_1=1+k, quad C=j-k_1, quad W=b+ell. $
The seven principal determinants, for $3,7,11,13,28,56,58$, are respectively
$ D_0,D_0,D_11,D_1,D_2,D_3,D_3>0. $
Define population differences and resident coordinates by
$ X=(i+m-h e+q(a+ell))/D_1, quad Y=(q-h e+m-i k)/D_2, \
 z=B_3(g-h)/D_3, quad sigma=(D_0(h-i-m)-g ell)/D_11, \
 x=1-a-ell+b X, quad u=1+d-e-d x-f X, \
 w=k_1+j Y, quad v=1+l j z/B_3. $
The positive resident coordinate lists are
#table(columns: (0.55fr, 1fr, 3.5fr), align: (center, center, left),
 table.header([Support], [Species], [Coordinates in that order]),
 $3$, $(0,1)$, $(1-W/D_0,1+c W/D_0)$,
 $7$, $(0,1,2)$, $(1-W/D_0,1+c W/D_0,A)$,
 $11$, $(0,1,3)$, $(1-(b sigma+ell)/D_0,1+c(b sigma+ell)/D_0,1-sigma)$,
 $13$, $(0,2,3)$, $(x,u,1+X)$,
 $28$, $(2,3,4)$, $(1+d-e-f Y,1+Y,w)$,
 $56$, $(3,4,5)$, $(1+z,1+j z/B_3,v)$,
 $58$, $(1,3,4,5)$, $(I,1+z,1+j z/B_3,v)$)
If only 58 is occupied, its positive resident block on species 3,4,5 is exactly the block of 56; species 1 does not feed these rows.

The remaining quantities are
$ A=1+f+(d+c e)W/D_0, quad B_0=h-1-i-m-g W/D_0, \
 E=h A-B_0=1+i+m+h f+(g+h(d+c e))W/D_0, \
 A_11=1+f sigma+(d+c e)(b sigma+ell)/D_0, quad C_11=j sigma-k_1, \
 F=c x-I, quad G=k_1+j X, quad H=a+ell-1-b Y, \
 J=1+l k+l j Y, quad K=1-a+b z+ell(v-1), \
 M=f z-(1+d-e), quad D=l-1. $
The exact growth rates are
#block(breakable: false)[
#table(columns: 7, align: center,
 table.header([Support], [Row 0], [Row 1], [Row 2], [Row 3], [Row 4], [Row 5]),
 $3$, $0$, $0$, $A$, $-B_0$, $-C$, $-D$,
 $7$, $0$, $0$, $0$, $E$, $-C$, $-D$,
 $11$, $0$, $0$, $A_11$, $0$, $-C_11$, $-D$,
 $13$, $0$, $-F$, $0$, $0$, $G$, $-D$,
 $28$, $-H$, $I$, $0$, $0$, $0$, $J$,
 $56$, $K$, $I$, $-M$, $0$, $0$, $0$,
 $58$, $K+a I$, $0$, $-M+e I$, $0$, $0$, $0$)
]
All these expressions follow from the resident linear equations. The exact checker verifies every displayed resident equation and every growth row, including the unused row 5.

== Source alternatives and signs forced by a hypothetical mixture

At support 11,
$ x_3(11)=1-sigma=-D_0 B_0/D_11. $
Thus physical 11 forces $B_0<0$. Since $E>h f>0$, mean row 3,
$ -B_0 w_3+E w_7<=0, $
then excludes any coexistence of occupied 11 with 3 or 7. Only sources 3, optionally 7, or source 11 alone remain.

Normalize the weight of 3 or 11 to one. Let $beta,gamma>0$ be the weights at 13 and 28; let $omega>0$ be the combined terminal weight, and $theta in [0,1]$ its fraction at 58. Write
$ M_theta=M-e I theta, quad K_theta=K+a I theta. $
For source 3, denote the optional weight at 7 by $eta>=0$. Mean row 1 gives
$ F beta>=I[gamma+(1-theta)omega]>0. $
Consequently $F>0$. From $x=1-a-ell+b X$ we get $X>0$, and the exact identity
$ D_1 F=b c(i+m-h e)-b q-(D_0+c ell)L $
gives $i+m>h e$. In particular $G>0$.

For sources 3(+7), row 3 gives $E eta<=B_0$, so $h>i+m$; row 4 gives $C>0$. Therefore $e<1$ and the source gain $A>0$.
For source 11, row 4 gives $C_11>=G beta>0$. Hence $sigma>0$ and $h>i+m$; physical $x_3(11)>0$ also gives $sigma<1$. It follows that $e<1$, and
$ C_11<C sigma, quad A_11>f sigma>0, quad C>0. $
The formula for $A_11$ contains no $-e$ term because species 1 is resident.

Let $A_s$ denote $A$ or $A_11$. Mean row 2 gives $A_s<=M_theta omega$, so $M>0$. Set $A_+=1+d-e>0$. Since $M=f z-A_+$, we have $z>0$, $g>h$, and $q>i+m$. The exact identity
$ q(x-1)=i+m-h e-L X $
therefore gives $x-1<(i+m)/q<1$, and hence $0<F<c-1<I$. In particular $c>1$ is a consequence, not a feasibility premise. Moreover
$ f(z-X)=M+u+d x>0, quad K=x+b(z-X)+ell v>0. $
Thus $z>X>0$, $K_theta>0$, and mean row 0 forces $H>0$. Neither mean row 5 nor $l>1$ has been used.

== A common source ratio and a strictly positive gap

For sources 3(+7), $E+B_0=h A$ and $E>h f$ give
$ G beta<=C(1+eta)<=C h A/E<C A/f. $
For source 11,
$ G beta<=C_11<C sigma<C A_11/f. $
Thus both alternatives obey the same strict inequality $f G beta<C A_s$.

The face coordinates satisfy
$ H=b(X-Y)-x, quad K+H=b(z-Y)+ell v, quad w=k_1+j Y. $
Since $x,w,X,C>0$, the identity
$ j(b G-C H)=b[k_1^2+j k_1 X+C w]+j C x>0 $
shows $b G-C H>0$. The population difference then supplies the compensation
$ Delta:=G(K+H)-C H z \
  =(z-X)(b G-C H)+G x+H k_1(1+X)+ell G v>0. $
All optional terms are nonnegative and the other displayed terms retain strictness. It follows that
$ N:=I f G(K+H)-C F H M \
  =f(I-F)G(K+H)+f F Delta+C F H A_+>0. $
This argument does not impose an upper bound on $v$. Indeed $v=1+l j(g-h)/D_3>1$ in the relevant region.

== Terminal insertion and the contradiction

Always $a I-H=D_0-ell+b Y$. If source 3 is occupied, its positive species-0 coordinate gives $D_0>b+ell$, so
$ a I-H=(D_0-b-ell)+b(1+Y)>0. $
For source 11, its positive species-0 coordinate gives $D_0>b sigma+ell$. Also $C_11>0$ gives $sigma>k_1/j$, while $w>0$ gives $Y>-k_1/j>-sigma$. Hence
$ a I-H=(D_0-b sigma-ell)+b(Y+sigma)>0. $
The remaining mean inequalities are
$ A_s<=M_theta omega, quad H gamma>=K_theta omega, \
 F beta>=I[gamma+(1-theta)omega]. $
Together with $f G beta<C A_s$ these imply
$ I f G[K+H+theta(a I-H)]<C F H M_theta<=C F H M. $
Since $theta>=0$ and $a I-H>0$, this contradicts $N>0$. The endpoint cases $theta=0,1$ and $eta=0$ are included, as are all optional-zero coefficient boundaries.

== Complete coverage and verification boundary

Fresh enumeration of the four canonical patterns gives 41 roots. Complete coverage requires 111 obligations: 56 applications of the guarded local theorem and 55 arithmetic refutations. Their distribution is
#table(columns: (1.9fr, 0.55fr, 0.75fr, 1.1fr), align: center,
 table.header([Canonical key], [Roots], [Obligations], [Analytic / arithmetic]),
 raw("662918460:62808000"), [10], [17], [6 / 11],
 raw("6a3918810:a3808000"), [10], [31], [17 / 14],
 raw("6a3928810:a3828000"), [11], [32], [15 / 17],
 raw("6a6852808:a6800008"), [10], [31], [18 / 13])
The arithmetic obligations use regenerated, hash-bound assertions and independent Z3 and proof-checking cvc5 replays. The local helper accepts only the four exact keys, one of their seventeen mapped support families, positive resident facts and consistent sign records. No extra invasion-sign guard is required.

The exact certificate checks 67 polynomial identities: seven positive determinants, all 42 face equations, and eighteen source and compensation identities. Independent symbolic and direct-matrix reconstructions agree. Lean's #raw("PopulationCompensation") proves five generic implications: coefficient compensation, population compensation, strict-gap positivity, source compression and the weighted-row contradiction. The module has a fresh kernel replay, an integrated root build and a transitive standard-axiom audit. The case-specific applicability and sign deductions above are written proofs supported by exact arithmetic; the dynamical permanence bridge and full classification are not claimed as end-to-end Lean formalizations.
