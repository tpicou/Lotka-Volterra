= A comparison of actual source and terminal populations <app-profile-562>

The canonical class `562909610:540100400` admits a strict product comparison obtained from actual population averages. Normalize the full positive equilibrium to $bold(1)$ and the diagonal to $-1$:
$ B=mat(-1,0,a,0,0,-b;
 0,-1,0,0,c,0;
 0,0,-1,-d,0,-e;
 0,f,g,-1,0,0;
 h,-i,0,0,-1,-j;
 0,0,0,k,l,-1), quad r_0=-B bold(1). $
All twelve magnitudes are strictly positive, and the displayed labels are canonical.

The local theorem selects both fixed supports $23,53$, a nonempty terminal subset of $44,45,60$, and a nonempty middle subset of either $26,30,58$ or $27,58$. The two middle sectors overlap in the singleton $58$, giving nine distinct middle choices and $63$ exact support families. Every selected face is physical and every selected mixture mass is strictly positive. No separate invasion-sign hypothesis is imposed. We prove that the mean growth vector cannot be componentwise nonpositive.

Put
$ S=d+e, quad Q_1=1+c i, quad T=h(a e+b)+j. $
The principal determinants at $23,26,27,30,44,45,53,58,60$ are respectively
$ Q_1, quad Q_1, quad Q_1, quad Q_1(1+d g), \
 1+d g+e g k, quad 1+d g+e g k, quad 1+l T, \
 Q_1+j(k f c+l), quad (1+d g)(1+j l)+e g k. $
They are positive throughout the parameter domain.

== Actual blocks and forced terminal signs

Write $A=23$, $C=53$, and normalize the selected terminal masses to obtain an actual average population vector $D$. Growth is affine, so evaluating it at $D$ gives the terminal mean growth. Every middle support has species $1,3,4$ resident. Every terminal has species $2,3,5$ resident and species $1$ absent. Every selected support outside the middle block has species $2$ resident; every selected support outside the terminal block has species $4$ resident. Saturation therefore implies
$ g_2("middle")<=0, quad g_4(D)<=0. $

At the fixed face $A$, the literal equations give
$ x_2(A)=1+S, quad x_0(A)=1+a S+b, \
 v_A:=x_4(A)-1=frac(h(a S+b)+j,Q_1)>0, \
 x_1(A)=1+c v_A, \
 G:=g_3(A)=1+f c v_A+g S>g S, \
 U:=-g_5(A)=k-1-l v_A. $
At $C$, put $t=x_5(C)-1$ and $V=x_4(C)-1$. Then
$ t=frac(l(h a d+i)-k,1+l T), \
 V=frac(h a d+i+T k,1+l T)>0, \
 t=-k+l V, quad x_2(C)-1=d-e t, \
 K:=g_1(C)=1+c V>0, \
 E:=-g_3(C)=f-1-g[x_2(C)-1]. $
All other selected supports have species $3$ resident. Since $G>0$, saturation in row $3$ forces $E>0$.

Write the actual terminal average as
$ x_0(D)=Z_0>=0, quad x_1(D)=0, \
 x_2(D)=1+X, quad x_3(D)=1+u, \
 x_4(D)=1-v, quad x_5(D)=1-w. $
The shared resident equations are
$ u=g X-f, quad X=-d u+e w, quad l v=w+k u. $
The row $1$ rate is $-M=1-c v$. All other selected row $1$ rates vanish except $K>0$ at $C$, so $M>0$ and $v>1/c$. Actual nonnegative terminal populations give $v<=1$, while resident positivity gives $u>-1$ and $w<1$. Eliminating the shared equations yields
$ (1+d g+e g k)w=l v(1+d g)+k f>0, \
 (1+d g)X=d f+e w>0. $
Hence $0<w<1$, $X>0$, and
$ u<e w/d<e/d. $
The retained mean row $4$ inequality is
$ g_4(D)=h(Z_0-1)+i+v+j w<=0. $
It follows that $Z_0<1$ and
$ h>i+v+j w>i+1/c. $
Consequently the terminal row $0$ gain satisfies
$ L:=g_0(D)=1-Z_0+a X+b w>0. $
This deduction retains the positive species $0$ population at terminal $45$; the terminal block is not replaced by a face with species $0$ absent.

== Strict comparison with the actual fixed face

Set $delta=X-[x_2(C)-1]$ and $W=t+w$. Subtracting the actual equations at $C$ and $D$ gives
$ g delta=E+1+u>0, \
 e W=delta+d(1+u)>0, \
 h[x_0(C)-Z_0]=V+v+j W-g_4(D)>0. $
The last inequality uses the actual mean $g_4(D)<=0$, rather than separate signs for its selected terminal faces. Therefore
$ L=x_0(C)-Z_0+a delta+b W>a delta>a E/g. $ <eq-profile-562-L>

There is also a strict row $1$ ratio comparison:
$ v K-V M=v+V>0, quad K/M>V/v. $
Once $U>0$ has been proved in the appropriate middle sector, its definition gives $k>1$. The actual resident positivity $x_5(C)=1+t>0$ then implies
$ l V=k+t>k-1, quad frac(K,M)>frac(k-1,w+k u). $ <eq-profile-562-K>
The denominator $w+k u=l v$ is positive. In particular, the argument does not assume that $u$ is nonnegative.

== Two signs at support fifty-eight

Whenever $58$ is selected, put
$ w_(58)=1-x_5(58), quad y_(58)=x_4(58)-1, \
 u_(58)=x_3(58)-1. $
Its literal resident equations give
$ Q_1 y_(58)=j w_(58)-h, \
 x_1(58)=1+c y_(58)>0, \
 u_(58)=f c y_(58)-g, \
 -w_(58)=k u_(58)+l y_(58). $
Because $h>i+1/c=Q_1/c$, the physical row $1$ population implies
$ j w_(58)>h-Q_1/c>0. $
Thus $w_(58)>0$. If $u_(58)>=0$, the final resident equation forces $y_(58)<0$, which contradicts $u_(58)=f c y_(58)-g$. Hence $u_(58)<0$, and its missing species $2$ growth obeys
$ K_(58):=g_2(58)=1-d u_(58)+e w_(58)>1. $ <eq-profile-562-58>

== Middle subsets of twenty-six, thirty, and fifty-eight

Let $B_m$ denote the normalized actual middle average in this sector. All three possible supports have species $0$ absent. Put
$ zeta=1-x_2(B_m), quad tau=1-x_5(B_m), \
 u_B=x_3(B_m)-1, quad y_B=x_4(B_m)-1. $
At $26$ and $30$, one has $x_5=0$; at a selected $58$, the preceding argument gives $w_(58)>0$. Consequently $tau>0$. The common resident equations and missing growth rows are
$ u_B=f c y_B-g zeta, \
 g_2(B_m)=zeta-d u_B+e tau<=0, \
 H:=-g_0(B_m)=a zeta-b tau-1, \
 L_B:=g_5(B_m)=tau+k u_B+l y_B. $
The only other nonzero row $0$ contribution is $L>0$ from the terminal block. Thus row $0$ saturation forces $H>0$, which in turn forces $zeta>0$. The weak mean row $2$ inequality now gives
$ u_B>=frac(zeta+e tau,d)>0. $
The resident row $3$ equation then gives $y_B>0$. Hence
$ L_B>tau+k u_B>0. $
All selected row $5$ rates outside the middle block vanish except $-U$ at $A$. Saturation therefore forces $U>0$, proving $k>1$ and making #link(<eq-profile-562-K>)[the row $1$ ratio comparison] available.

Since $H<a zeta$, #link(<eq-profile-562-L>)[the strict terminal gain comparison] implies
$ frac(L,H)>frac(E,g zeta). $
Moreover $G>g S$, $tau>0$, and $u<e/d$ give
$ G u_B>frac(g S(zeta+e tau),d) \
 >g zeta(1+e/d)>g zeta(1+u). $
Since $k>1>w$, the exact difference
$ G(tau+k u_B)-g zeta(w+k u) \
 =G tau+k[G u_B-g zeta(1+u)]+g zeta(k-w) $
is strictly positive. Combining this with
$ frac(L_B,U)>frac(tau+k u_B,k-1), \
 frac(K,M)>frac(k-1,w+k u), quad frac(L,H)>frac(E,g zeta) $
yields
$ G L_B K L>U E M H. $

Let $a_A,a_B,a_C,a_D$ be the four positive block masses. Saturation in rows $3,5,1,0$, respectively, would require
$ G a_A<=E a_C, quad L_B a_B<=U a_A, \
 K a_C<=M a_D, quad L a_D<=H a_B. $
Multiplication and cancellation of these positive masses gives the opposite product inequality. This contradiction includes all weak mean row $2$ boundaries, even when individual middle faces have different nonresident signs.

== The middle pair twenty-seven and fifty-eight

The remaining middle choices are $\{27\}$, $\{58\}$, and $\{27,58\}$. The singleton $27$ is impossible in row $0$, since its row $0$ rate is zero while $L>0$. The singleton $58$ is impossible in row $2$ by #link(<eq-profile-562-58>)[its strictly positive missing-species growth]. Thus both supports must be selected.

Write $u_(27)=x_3(27)-1$ and $y_(27)=x_4(27)-1$. Since $K_(58)>1$, row $2$ saturation forces
$ Z:=-g_2(27)=d u_(27)-1-e>0. $
The literal resident and growth equations give
$ u_(27)=f c y_(27)-g, \
 L_(27):=g_5(27)=1+k u_(27)+l y_(27). $
Hence $u_(27)>0$, $y_(27)>0$, and
$ L_(27)>1+k u_(27)>0. $
Row $5$ saturation forces $U>0$ and $k>1$. Row $0$ saturation forces a positive loss at $58$:
$ H_(58):=-g_0(58)=a-b w_(58)-1>0. $
Because $w_(58)>0$, one has $H_(58)<a$. Thus #link(<eq-profile-562-L>)[the actual terminal comparison] gives
$ frac(L,H_(58))>E/g. $
The bounds $Z<d u_(27)$, $K_(58)>1$, and $u<e/d$ imply
$ G K_(58) u_(27)>g S u_(27)>g Z(1+u). $
Here $1+u>0$ is actual resident positivity. Since $k>w$, the exact identity
$ G K_(58)(1+k u_(27))-g Z(w+k u) \
 =G K_(58)+k[G K_(58)u_(27)-g Z(1+u)] \
 quad +g Z(k-w) $
has a strictly positive right-hand side. Combining it with
$ frac(L_(27),U)>frac(1+k u_(27),k-1), \
 frac(K,M)>frac(k-1,w+k u), quad frac(L,H_(58))>E/g $
proves
$ G L_(27) K_(58) K L>U Z H_(58) E M. $

The five actual positive masses obey the reverse product. In detail, saturation in rows $3,5,2,1,0$ requires
$ G a_A<=E a_C, quad L_(27) a_(27)<=U a_A, \
 K_(58) a_(58)<=Z a_(27), quad K a_C<=M a_D, \
 L a_D<=H_(58) a_(58). $
Multiplication cancels every positive mass, producing the contradiction. This completes the proof for all $63$ exact local families.

== Exact checking and fresh coverage

The standard-library helper reconstructs the nine literal face systems and checks $118$ exact integer-polynomial identities. It admits precisely the $63$ proved support families for the canonical key, requiring positive selected residents and rejecting malformed or contradictory records. Independent reconstruction checked $117$ identities at the nine actual faces; all $63$ admissible family controls and $2,828$ malformed or deleted-guard controls passed. The written sign argument was reviewed independently of the identity checks.

Fresh scanner coverage contains six roots and $18$ obligations: $12$ applications of the local theorem and six arithmetic refutations independently replayed by Z3 and proof-checking cvc5. Three solver controls passed, and the replay binds the exact proof, helper, scanner output, and unchanged dependencies. This gives a complete exact coverage certificate for the canonical class. The written real-inequality argument and the global dynamical bridge retain separate verification status; no end-to-end Lean classification is claimed.
