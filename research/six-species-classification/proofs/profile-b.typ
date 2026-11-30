= A twelve-interaction exclusion by averaged populations <app-profile-b>

The class `1c9530a20:40430800` admits a uniform cone exclusion that uses actual source and terminal populations. Displayed species map to canonical species by $(4,2,3,5,0,1)$. Normalize the full positive equilibrium to $bold(1)$ and the diagonal to $-1$:
$ M=mat(-1,-a,-b,0,0,0;
 0,-1,c,d,0,0;
 e,0,-1,0,0,f;
 0,-g,0,-1,h,-i;
 j,0,0,-k,-1,0;
 0,0,0,l,0,-1), quad r=-M bold(1). $
All twelve magnitudes $a,b,c,d,e,f,g,h,i,j,k,l$ are strictly positive. Set
$ P=1+b e, quad D_0=P+a c e, quad K=1+i l. $

The local theorem selects a nonempty subset of source supports $7,15,23$, both supports $27,57$, and a nonempty subset of terminal supports $44,45,46$. Every selected equilibrium is physical and every selected mass is strictly positive. These choices give $49$ exact support families. No individual invasion sign is an additional hypothesis. We show that a componentwise nonpositive mean growth vector is impossible.

The principal determinants on supports $7,15,23,27,44,45,46,57$ are, respectively,
$ D_0, quad D_0+d g P, quad D_0, quad 1+d g+h k+a d h j, \
 K, quad P K, quad K+c f g l+d g, quad K+h k. $
They are all positive, so the face equations below have no denominator ambiguity.

== Aggregation and the first forced signs

Normalize the masses separately within the source and terminal blocks. Let $A,C$ denote their average population vectors, with growth rates evaluated at those averages. Let $B,D$ denote the equilibria on supports $27,57$. Linearity of growth makes this aggregation exact.

Every source has species $0,1,2$ resident and species $5$ absent. Every terminal has species $2,3,5$ resident and species $4$ absent. All other selected supports have species $3$ and species $0$ resident. Saturation in these two rows therefore implies
$ g_3(A)<=0, quad g_0(C)<=0. $ <eq-profile-b-unused-rows>

Put $Y=x_3(B)-1$ and $z=x_3(D)-1$. Literal face equations give
$ Y=(g c+h j(a c+b)+i)/(1+d g+h k+a d h j)>0, \
 z=(g+h j(a+b))/(K+h k)>0, \
 G_B:=g_5(B)=1+l Y>0, \
 G_D:=g_2(D)=1+e(a+b)+f l z>0. $
Rows $2$ and $5$ consequently force
$ E_B:=-g_2(B)>0, quad U_A:=-g_5(A)>0. $

Write
$ S=x_3(A), quad V=x_4(A), quad T_0=1-S, quad R=1-x_1(A). $
Since $U_A=l T_0-1>0$, we have $T_0>0$. The source resident rows imply
$ R D_0=d P T_0+c f. $ <eq-profile-b-source-identity>
Physical $x_1(A)>0$ now gives
$ 0<R<1, quad d T_0<R D_0/P. $
The source row $3$ also gives
$ h(1-V)-g R=i+T_0-g_3(A)>0. $
As $V>=0$, it follows that $h>g R$.

== A source comparison compensated by row three

Set $u=x_1(B)-x_1(A)$, $X_A=x_2(A)>0$, and $Delta_s=x_3(B)-S$. Differences of resident equations yield
$ E_B=e a u-P X_A, quad d Delta_s=u+c X_A. $
Thus $u,Delta_s>0$. With $G_A:=g_4(A)$, the exact row comparison is
$ e h G_A+e g_3(A)-j h E_B \
 =j h X_A+e(h k+1)Delta_s+e g u>0. $ <eq-profile-b-source-comparison>
The weak inequality $g_3(A)<=0$ therefore implies $e G_A>j E_B$. In particular $G_A>0$. Saturation in row $4$ then forces $V_C:=-g_4(C)>0$.

== Terminal populations give a strict growth bound

At support $46$, the species $0$ growth numerator is
$ a c e K+a h(c f l+d)+b e(d g+K)+b f h l+K+c f g l+d g>0. $
The denominators at $44,45$ also show
$ g_0(44)=P x_0(45). $
Thus physical $45$ cannot occur together with $44$ or $46$ in a saturated selected mixture: their mean species $0$ growth would be strictly positive. Support $46$ alone is excluded for the same reason. The remaining terminal choices are $45$, or $44$ with optional $46$.

For terminal $45$, let $y=x_3(C)-1$. The identities
$ P(x_0(C)-1)=a-b f l y, \
 V_C=k y-1-j(x_0(C)-1) $
show that $y<=0$ would force $V_C<0$. Hence $y>0$, and
$ G_C:=g_1(C)=D_0/P+(c f l/P+d)y>D_0/P>d T_0. $ <eq-profile-b-terminal45>

For a terminal block consisting of $44$ with optional $46$, we instead have $x_0(C)=x_4(C)=0$. Set $q=1-x_1(C)$ and $y=x_3(C)-1$. Its resident rows give
$ K y=g q-h, quad x_2(C)-1=-e+f l y, \
 g_0(C)=P+a q-b f l y. $
Because $g_0(46)>0$ and $g_0(C)<=0$, necessarily $g_0(44)<=0$. At $44$ the quantity $y_(44)=(g-h)/K$ satisfies
$ g_0(44)=P+a-b f l y_(44)<=0, $
so $y_(44)>0$. On the entire terminal block the growth can be written
$ g_0(C)=P+a h/g+(a K/g-b f l)y. $
Its intercept is positive and its value at $y_(44)>0$ is nonpositive, so its slope is strictly negative. Therefore $g_0(C)<=0$ forces $y>0$.
#block(breakable: false)[
It follows that
$ q=(h+K y)/g>h/g>R. $
]
The exact identity
$ b G_C+c g_0(C)=(b+a c)q+c+b d y $
then yields
$ G_C>((b+a c)/b)R>(D_0/P)R>d T_0, $ <eq-profile-b-terminal44>
where the middle comparison uses $(b+a c)P-b D_0=a c>0$.

Thus $G_C>d T_0>0$ in either terminal case. Saturation in row $1$ now forces $I_D:=-g_1(D)>0$.

== The two pair inequalities

Put $delta=z-y$, $X=x_2(C)>0$, $W=x_4(D)>0$, and $Delta_0=x_0(D)-x_0(C)$. The actual terminal and support $57$ equations imply
$ K delta=g x_1(C)+h W>0, \
 G_D=X+e Delta_0+f l delta, \
 V_C=j Delta_0-k delta-W. $
Consequently
$ j G_D-e V_C=j X+(j f l+e k)delta+e W>0. $
Combining this inequality with #link(<eq-profile-b-source-comparison>)[the compensated source comparison] gives
$ G_A G_D>E_B V_C. $ <eq-profile-b-first-pair>

The middle face has $x_1(B)=1-c+d Y>0$, while $I_D=c-1-d z<c-1$. The terminal bounds above therefore give
$ Y G_C>d T_0 Y>T_0(c-1)>T_0 I_D. $
The additional exact identity
$ T_0 G_B-U_A Y=T_0+Y>0 $
proves
$ G_B G_C>U_A I_D. $ <eq-profile-b-second-pair>
All factors used in these multiplications and divisions have already been proved strictly positive.

Let $alpha,beta,gamma,eta>0$ be the total masses of $A,B,C,D$. The saturated rows $4,5,1,2$ would require
$ G_A alpha<=V_C gamma, quad G_B beta<=U_A alpha, \
 G_C gamma<=I_D eta, quad G_D eta<=E_B beta. $
Multiplying and cancelling the four positive masses gives
$ G_A G_B G_C G_D<=U_A E_B V_C I_D. $
This contradicts #link(<eq-profile-b-first-pair>)[the first pair inequality] and #link(<eq-profile-b-second-pair>)[the second pair inequality], proving the local theorem.

== Exact verification and full class coverage

The helper `profile_b.py` checks $61$ exact integer-polynomial identities, binds the literal canonical matrix, and admits exactly $49$ families with positive selected residents. Independent review reconstructed all eight equilibria, checked $84$ identities and eight positive determinants, and rejected deleted resident or scope hypotheses.

Fresh coverage has four roots and $13$ obligations: nine analytic applications and four arithmetic refutations replayed by Z3 and proof-checking cvc5, with solver controls and source hashes recorded. This establishes the class certificate under the written sign proof; it is not an end-to-end Lean formalization.
