= Four comparisons of actual populations <app-profile-a>

The class `1c9530a20:140500800` admits a uniform cone exclusion using four strict comparisons. Displayed species map to canonical species by $(5,0,4,3,1,2)$. Normalize the full positive equilibrium to $bold(1)$ and the diagonal to $-1$:
$ M=mat(-1,a,0,0,-b,c;
 -d,-1,e,0,0,0;
 0,0,-1,-f,0,g;
 0,0,h,-1,i,0;
 j,0,0,0,-1,0;
 -k,0,0,-l,0,-1), quad r=-M bold(1). $
All twelve magnitudes $a,b,c,d,e,f,g,h,i,j,k,l$ are strictly positive. Put
$ P=1+a d, quad Q=P+b j, quad K=1+c k, \
 H=1+f h+g h l, quad L=K(1+f h)+g h l, quad J=k+i j l, \
 N=b j H+c f h k+c i j l+c k+f h+g h l+1. $

The local theorem selects a nonempty subset of source supports $7,15,23$, both supports $27,57$, and a nonempty subset of terminal supports $44,45,46$. Every selected equilibrium is physical and every selected mass is strictly positive. These choices give $49$ support families. No individual invasion sign is an additional hypothesis. We prove that a componentwise nonpositive mean growth vector is impossible.

The principal determinants on supports $7,15,23,27,44,45,46,57$ are respectively
$ P, quad P(1+f h), quad Q, quad Q, quad H, quad L, quad H, quad 1+b j+c J. $
They are positive, so the following face equations have no denominator ambiguity.

== Aggregation and the first signs

Normalize masses separately within the source and terminal blocks. Let $A,C$ denote their actual average populations and let $B,D$ denote the equilibria on supports $27,57$. Growth is affine, so this aggregation preserves every mean growth equation. Every source has species $0,1,2$ resident and species $5$ absent. Every terminal has species $2,3,5$ resident and species $4$ absent. Only the source block can contribute nonzero row $3$ growth, and only the terminal block can contribute nonzero row $0$ growth. Thus saturation implies
$ g_3(A)<=0, quad g_0(C)<=0. $

Define
$ G_A=g_4(A), quad U_A=-g_5(A), quad E_B=-g_2(B), quad G_B=g_5(B), \
 G_C=g_1(C), quad V_C=-g_4(C), quad G_D=g_2(D), quad I_D=-g_1(D). $
For positive block masses $alpha,beta,gamma,eta$, the four other saturated rows become
$ alpha G_A<=gamma V_C, quad eta G_D<=beta E_B, \
 gamma G_C<=eta I_D, quad beta G_B<=alpha U_A. $ <eq-profile-a-four-rows>

Set $p=(a e+c)/Q>0$. The literal face $27$ equations give
$ x_0(B)=1-p, quad x_4(B)=1-j p, quad x_3(B)=1-h-i j p, \
 G_B=1+k p+l(1-x_3(B))>0. $
The literal face $57$ equation gives
$ (1+b j+c J)G_D=N+a(f i j+g J)>0. $
Consequently the saturated rows $5$ and $2$ force $U_A,E_B>0$.

== A source comparison compensated by row three

Set $X=x_2(A)>0$, $T=x_0(A)-x_0(B)$, $V=x_4(B)-x_4(A)$, and $R=x_3(B)-x_3(A)$. The actual resident equations imply
$ P T=a e X+b V, quad G_A=j T+V, \
 E_B=f R-X, quad g_3(A)=h X+R-i V<=0. $
In particular, $E_B<=f i V-(1+f h)X$, so $V>0$. The exact compensated comparison is
$ P f i G_A-Q E_B \
 =[f i j a e+Q(1+f h)]X-Q f g_3(A)>0. $
It follows that $G_A>0$ and
$ frac(G_A,E_B)>frac(Q,P f i). $ <eq-profile-a-first>
The saturated row $4$ now forces $V_C>0$.

== Source separation and a comparison across the two blocks

Let $F=1+h(f-g)-i$. The literal source equations give
$ g_3(7)=F, quad x_3(15)=frac(F,1+f h), quad g_3(15)=0, \
 g_3(23)=F+i x_4(23). $
If physical support $15$ occurs, then $F>0$. It cannot share the source block with $7$ or $23$: each would have strictly positive row $3$ growth, contradicting $g_3(A)<=0$. Hence the source block is either $15$ alone, or a subset of $7,23$. In the latter case $x_3(A)=0$; in the former $x_4(A)=0$ and $g_3(A)=0$.

Now set
$ T=x_0(A)-x_0(C), quad X=x_2(C)-x_2(A), \
 R=x_3(C)-x_3(A), quad Z=x_5(C)>0, quad V=x_4(A)>=0. $
The actual resident row differences imply
$ X=-f R+g Z, quad R=h X-i V+g_3(A), \
 (1+f h)X=g Z+f i V-f g_3(A)>0. $
Thus $X>0$. Also $R>0$: for sources $7,23$ it equals the positive resident $x_3(C)$; for source $15$ alone it equals $h g Z/(1+f h)>0$.

The actual row $5$ difference gives
$ U_A=k T-l R-Z<k T, $
so $T>0$. Keeping the possibly nonzero terminal row $0$ residual, the differences in rows $0,1$ give
$ a G_C=P T+b V+c Z-g_0(C)+a e X>P T. $
Therefore
$ frac(G_C,U_A)>frac(P,a k). $ <eq-profile-a-third>
In particular $G_C>0$, and the saturated row $1$ forces $I_D>0$. These comparisons used actual averages; no auxiliary equilibrium was assumed physical.

== A terminal comparison with its row zero residual

Set $X=x_2(C)>0$, $W=x_4(D)>0$, $Y=x_1(C)>=0$, and $E=g_0(C)<=0$. Eliminate differences in the common resident rows $3,5$, retaining the terminal row $0$ residual. This gives
$ K V_C=j c l h X-[K+j(b+c l i)]W-j a Y+j E, \
 K G_D=L X+[-f i K+g(k b-l i)]W+g k a Y-g k E. $
The exact determinant identity
$ L[K+j(b+c l i)]+j c l h[-f i K+g(k b-l i)]=K N $
has a strictly positive right side. Subtraction therefore yields
$ K(j c l h G_D-L V_C) \
 =K N W+j a[g k c l h+L]Y-j[g k c l h+L]E>0. $
The first summand is strictly positive, and the other two are nonnegative. Consequently
$ frac(G_D,V_C)>frac(L,j c l h). $ <eq-profile-a-second>

== The final comparison and contradiction

Set $T=x_0(D)-x_0(B)$, $Z=x_5(D)>0$, and $beta_0=x_1(B)>0$. The common resident rows give
$ x_4(D)-x_4(B)=j T, quad x_3(D)-x_3(B)=i j T. $
The remaining differences imply
$ G_B=J T+Z, quad I_D=d T-beta_0, \
 c Z=a beta_0+(1+b j)T, quad a I_D=Q T-c Z. $
Since $I_D>0$, also $T>0$. In particular
$ Q G_B-a J I_D=(Q+c J)Z>0, $
which proves
$ frac(G_B,I_D)>frac(a J,Q). $ <eq-profile-a-fourth>

All eight rates in #link(<eq-profile-a-four-rows>)[the four saturated inequalities] are now strictly positive. Multiplication and cancellation of positive masses gives
$ frac(G_A G_D G_C G_B,E_B V_C U_A I_D)<=1. $
But #link(<eq-profile-a-first>)[the source comparison], #link(<eq-profile-a-second>)[the terminal comparison], #link(<eq-profile-a-third>)[the comparison across blocks], and #link(<eq-profile-a-fourth>)[the final comparison] give
$ frac(G_A G_D G_C G_B,E_B V_C U_A I_D) \
 >frac(Q,P f i) frac(L,j c l h) frac(P,a k) frac(a J,Q) \
 =frac(L J,f i j c l h k)>1. $
The last strict inequality is the positive polynomial identity
$ L J-f i j c l h k=k L+i j l(1+f h+c k+g h l)>0. $
This contradiction proves the local theorem, including equality in either unused saturated row.

== Exact verification and full class coverage

The helper `profile_a.py` checks $58$ exact integer-polynomial identities, binds the literal canonical matrix, and accepts exactly $49$ support families with all selected residents strictly positive. Its gate also requires the corresponding scopes and rejects inconsistent sign records.

The finite replay covers four roots with nine analytic applications and four arithmetic refutations. The theorem #raw("profile_a_end_to_end") derives the boundary coverage from the original sign assumptions and positive equilibrium, proves permanence, and constructs the unique positive forward solution for each positive initial condition.
