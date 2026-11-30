= Joint inputs in the rectangle family <app-joint-mn-rectangles>

The thirteen-interaction class #raw("54a528630:540408400") is the joint negative-common-input and positive-input extension of the correlated rectangle. Normalize the positive full equilibrium to $bold(1)$ and the diagonal to $-1$. The profile matrix is
$ B=mat(-1,0,a,0,b,0;
 0,-1,0,c,-d,n;
 -e,0,-1,0,0,0;
 -m,-f,g,-1,0,-h;
 -i,j,0,0,-1,0;
 0,0,0,l,0,-1), quad r=-B bold(1). $
All ordinary coefficients are positive; $m,n>=0$, with both positive in the stated class. The profile-to-canonical permutation is $(5,3,0,4,2,1)$.

The mandatory profile communities are $7,27,45$ and either $57$, or $56$ with optional $60$; community $23$ is optionally included in the $56$ branch. Require physicality of every selected face, the strict gains $g_4 (7)>0$, $g_5 (27)>0$, $g_1 (45)>0$, and either $g_2 (56)>0$ or $g_2 (57)>0$ for the selected terminal community, and $g_3 (7)<=0$. For the $56$ branch also require $g_0 (56)<=0$, and $g_0 (60)>0$ when $60$ is selected. We prove that none of these five exact families supports a positive saturated mixture. A separate shared-root certificate supplies two further families.

== Actual source reduction

Write
$ A=1+a e, quad L=1+b i, quad M=A+b i, quad B_0=b e, \
 u=a/b, quad q=b i, quad mu=b m, quad H=1+h l, quad C=c+n l. $
At community $27$, let $x_1=1+t$ and $x_3=1+Z$. The gain and loss quantities are
$ G_A=M/A+j(d-c-n), quad U_A=l-1, \
 E_B=(B_0 j t-M)/L, quad G_B=1+l Z, \
 G_C=H(1+d)+C(f+(g B_0+mu)/A), quad V_C=j-M/A, \
 G_D^v=(M+B_0 j)/L, \
 I_D^v=(d(a i-j)/L-1)H-C(f-g)-C mu(u+j)/L. $
The row-$1$ rates at $45,57$ are cleared by $H$. The virtual superscript records an algebraic expression; community $57$ need not be physical in the $56$ branch.

The actual growth rows force $U_A,E_B,V_C>0$. Hence $l>1$, $t>0$, $j>M/A>1$ and $v=j t-u>0$. Resident equations give
$ Z=(t+n)/c+d u/c+d v/(L c), \
 h=Z+g+f t+mu v/L. $
#block(width: 100%, breakable: false)[
The weak source row becomes
$ 1+Z+g(1+B_0/A)+mu(1/A+v/L)-f(d-c-n-t)<=0. $
]

It follows that $delta=d-c-n-t>0$ and $h>g$.

Put
$ D_theta=M/A+j d, quad theta=G_A/D_theta, \
 V=f d-(g B_0+mu)/A, \
 w=f(d-c-n)-1-h-(g B_0+mu)/A>=0, \
 P_E=(c+n)f M/A+j(c+n)(g B_0+mu)/A+D_theta (1+h)>0. $
The actual $23$ equations give $x_4=theta$, $g_3=P_E/D_theta$ and $g_5=-U_A$. Thus $0<theta<1$, $theta V=w+P_E/D_theta>w$, and $V>0$. For the $23$ fraction $lambda$ of the combined mass of communities $7$ and $23$, row $3$ gives
$ 0<=lambda<=w/(theta V)<1. $
The effective gain and loss are $G_A (1-lambda)$ and the constant $U_A$. If $23$ is absent take $lambda=0$. The virtual gap decreases with $lambda$, so its upper endpoint alone suffices. That endpoint is
$ F=P_E G_D^v G_B G_C-U_A V E_B V_C I_D^v>0. $ <eq-joint-mn-source>
This monotonicity avoids a separate four-core dependency.

== Exact positive source certificate

Use the actual losses $nu=V_C>0$, $omega=E_B>0$, and $l=1+l_0$:
$ A=1+B_0 u, quad L=1+q, quad M=A+q, quad J=M+A nu, \
 D_t=B_0 J, quad T=A(M+L omega), quad t=T/D_t, \
 d=c+n+delta+t, \
 Z=(t+n)/c+d(A+omega)/(B_0 c), \
 h=Z+g+f t+mu(1+omega)/B_0. $
All parameters used in this substitution are positive, except that the optional inputs may vanish.

For an explicit denominator-clearing recipe set
$ D_n=(c+n+delta)D_t+T, quad D=B_0 D_t c, \
 Z_n=B_0 T+n B_0 D_t+D_n (A+omega), \
 h_0=Z_n+g D+f T B_0 c, quad h_1=(1+omega)D_t c. $


#block(width: 100%, breakable: false)[
Define
$ P_0=(c+n)f M A D_t D+J(c+n)g B_0 D_t D \
 quad +(M D_t+J D_n)A(D+h_0), \
 P_1=J(c+n)D_t D+(M D_t+J D_n)A h_1, \
 G_D^n=A M+B_0 J, quad G_B^n=D+l Z_n, \
 I_0=D_n (A u q-J)-A D_t L. $
]

The remaining affine numerator factors are
$ G_0=A(D+l h_0)(D_t+D_n)+C(f A+g B_0)D D_t, \
 G_1=A l h_1 (D_t+D_n)+C D D_t, \
 I_0^v=I_0 (D+l h_0)-C(f-g)A D_t L D, \
 I_1^v=I_0 l h_1-C(A u+J)D_t D, \
 U_0=l_0 (f D_n A-g B_0 D_t)D, quad U_1=-l_0 D_t D. $
They satisfy
$ P_E=(P_0+mu P_1)/(A^2 D_t D), \
 G_D^v=G_D^n/(A L), quad G_B=G_B^n/D, \
 G_C=(G_0+mu G_1)/(A D D_t), \
 I_D^v=(I_0^v+mu I_1^v)/(A D_t L D), \
 U_A V=(U_0+mu U_1)/(A D_t D). $
Consequently the positive denominator $A^4 L D_t^2 D^3$ clears the displayed source endpoint inequality to
$ N(mu)=(P_0+mu P_1)G_D^n G_B^n (G_0+mu G_1) \
 quad -(U_0+mu U_1)omega nu(I_0^v+mu I_1^v)A^2 D. $

The constant coefficient is exactly the previously verified positive-input endpoint, with $3,100,926$ positive coefficients. After dividing the coefficients of $mu$ and $mu^2$ by the respective positive factors $J D_t c$ and $J D_t^2 c^2$, their complete expansions have $561,156$ and $89,047$ positive integer coefficients. The variable order is $(c,delta,g,f,B_0,u,q,nu,omega,l_0,n)$. The respective sorted coefficient hashes are
#raw("caffbabdd8a8e42ed4da912a46251a48e16c6963ad7fcb15172c084def625301")
and
#raw("e2918f78f4454096a5fa2e641abfbc2ce6cb86768e1044d68886ac81c848933d").
There are $265,380$ and $45,488$ terms independent of $n$. The constant endpoint is strictly positive also when $mu=0$. Thus every allowed optional-zero boundary is covered. Exact integer replay and an independent sparse polynomial reconstruction check every coefficient; an independent rational audit checks all factors and denominators.

== Physical terminal endpoints

The physical-terminal argument applies with $C=c+n l$ and the absent positive common-input coefficient set to zero. For completeness, hold the reduced variables fixed and put
$ b_0=L/(u+j), quad b_1=q/(j-1), quad S_5=H+l(f-g)>0. $
The weak $g_0 (56)$ and physical $x_4 (56)$ give $0<b_0<=b<b_1<A$. Physical $x_5 (56)$ is equivalent to $N_5 (b)=b S_5+l mu>0$, hence $N_5 (b_1)>0$. 

#block(width: 100%, breakable: false)[
The gain and cleared loss are
$ G_D=1+B_0/b, \
 I_{D b}=[d q-b(d j+1)]H-b C(f-g)-C mu. $
]

For every actual source fraction the cleared gap is affine in $b$. Its value at $b_0$ is positive by the source endpoint inequality and source monotonicity.

#block(width: 100%, breakable: false)[
At $b_1$,
$ l I_{D b}(b_1)+C N_5 (b_1)
 =-b_1 H[l(d+1-n)-c]<0, $
]

since $l>1$ and $d>c+n$. Thus its upper-endpoint loss is negative, and the gap is positive there too. Affine interpolation proves the $56$ gap.

For optional $60$, set $I=1+e$, $Delta=a+b j-L>=0$. Its fraction $rho$ satisfies $0<=rho<=Delta/(a I)<1$ by row $0$. The upper-endpoint gain and loss are $G_E=a I-Delta=M-b j>0$ and $I_E=a I_D-C g Delta$. The exact comparison is
$ L(G_E I_D^v-G_D^v I_E) \
 =Delta[(d j A+M)H+C(M f+g B_0 j)+C j mu]>=0. $
Cross multiplication transfers the virtual strict gap without requiring a sign for either virtual or endpoint loss. Interpolation in $rho$ proves the actual terminal-mixture gap. Multiplication of the four nonpositive growth-row inequalities would give the opposite product bound, completing the contradiction.

== Applicability and verification

The canonical families are $(41,51,54,60)$ and $(22,41,51,60)$ with optional $45,23$ independently. The two shared-root families are $(22,51,57,60)$ and $(22,23,51,57,60)$, with their own literal profile and guards. The helper checks the exact key, selected tuple, all resident Cramer facts and each required strict or weak growth flag before invoking its cached proof gate. The concrete matrix and terminal verifier has $64$ identities; the new source increments have $650,203$ coefficients. The earlier source endpoint is an explicit dependency. These exact algebraic verifications accompany the written sign argument and complete finite coverage; they do not constitute an end-to-end Lean proof of the dynamics.

The complete fresh replay for this class has four roots and thirteen obligations: seven analytic applications, four arithmetic refutations independently checked by Z3 and proof-checking cvc5, and two finite sign exclusions. All three controls pass. The dispatch audit rejects $362$ malformed or missing-guard inputs.

== A complete optional-edge rule

Return the optional entry $+k$ at profile position $(5,0)$ while allowing $k,m,n>=0$. Exact canonicalization gives eight distinct zero/positive specializations. Six are qualitatively permanent, precisely those with $k n=0$: the eleven-interaction base, the three single-input extensions, and the two admissible double-input extensions. The remaining two contain the all-positive profile cycle $0 arrow 5 arrow 1 arrow 4 arrow 0$, with coefficients $k,n,j,b$, and violate the necessary cycle condition. Thus this exact three-optional-edge family is qualitatively permanent if and only if $k n=0$; $m$ is unrestricted among nonnegative values. This is a complete family statement, not arbitrary edge-addition monotonicity, and counts no classes beyond the individual certificates already recorded.

