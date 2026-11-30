= A distinct five-community cone <app-distinct-five>

The canonical twelve-interaction pattern #raw("346c18460:240018400") has a different five-community obstruction. Normalize a positive full equilibrium to $bold(1)$ and each diagonal growth coefficient to $-1$ by positive coordinate and growth-row scalings. In zero-based canonical coordinates,
$ B=mat(-1,a,0,0,0,-b;0,-1,0,0,c,0;0,0,-1,0,d,e;0,0,-f,-1,0,-g;0,-h,-i,j,-1,0;k,0,0,ell,0,-1), quad r=-B bold(1). $
All twelve named coefficients are strictly positive. These scalings preserve the algebraic mixture inequalities; no common change of time is asserted.

*Local assertion.* The five occupied supports are $A=26$, $B=28$, $C=37$, $D=44$, $E=51$. Each has a positive resident equilibrium. Their seven indicated positive growth rates, at $(A,0),(A,5),(B,0),(B,1),(C,3),(D,4),(E,2)$, are recorded applicability guards. Under these assumptions no strictly positive mixture weights make every mean growth row nonpositive.

== Exact face formulas and the first necessary gap

Put
$ P=1+b k, quad Q=1+c h, quad R_B=1+d(i+f j), quad V_D=1+ell(e f+g), \
 q=i-j, quad T=a k+ell, quad S_0=d P+e T, quad S=i+j(f+g). $
The five principal determinants are respectively $Q,R_B,P,V_D,P Q$, all positive. Define numerator quantities by
$ A_0=(1+b)Q+a c S, quad A_2=(e-1)Q-d S, quad A_5=1-k+ell(f+g), \
 B_0=1-a+b, quad B_1=R_B+c[h+e(i+f j)+g j], \
 B_5=k-1-ell(g+e f)+d(k-1-ell g)i+d f(k-1)j+ell d f h, \
 C_3=P+f S_0+g T, quad C_4=P(j-h-1)-i S_0, \
 D_0=(a-1)V_D+b d ell f-b k, \
 L_i=d(1+ell g)+e k, quad L_j=f(d+e k)+g k, \
 D_4=V_D (1+h)+L_i i+L_j j, \
 E_2=Q(P-e ell)+d P q+e a c k q, \
 E_3=a c g k q-Q[P(1+f)+g ell]. $
Here $A_5,B_0$ are already actual rates. The complete actual growth dictionary is
#block(width: 100%, breakable: false)[
#table(columns: 7, align: center,
 table.header([Support], [Row 0], [Row 1], [Row 2], [Row 3], [Row 4], [Row 5]),
 $26$, $A_0/Q$, $0$, $-A_2/Q$, $0$, $0$, $A_5$,
 $28$, $B_0$, $B_1/R_B$, $0$, $0$, $0$, $-B_5/R_B$,
 $37$, $0$, $-(c-1)$, $0$, $C_3/P$, $-C_4/P$, $0$,
 $44$, $-D_0/V_D$, $-(c-1)$, $0$, $0$, $D_4/V_D$, $0$,
 $51$, $0$, $0$, $E_2/(P Q)$, $-E_3/(P Q)$, $0$, $0$)
]
#block(width: 100%, breakable: false)[
The resident equations and this dictionary are checked directly against the displayed matrix. The positive species-2 coordinate on $C$ is
$ x_2(C)=(P-S_0)/P=1-d-e T/P. $
]

Suppose positive weights at all five faces give nonpositive mean growth. Rows 0,2,3,4,5 force $D_0,A_2,E_3,C_4,B_5>0$ respectively; row 1 also forces $c>1$. Thus $A_2>0$ implies $e>1$, $E_3>0$ implies $q>0$, and physical $x_2(C)>0$ implies $0<d<1$. These strict signs are consequences of the hypothetical mixture, not nonzero-rate assumptions.

Temporarily denote actual positive rates and loss magnitudes by the corresponding lower-case symbols. The exact comparisons are
$ a_0>1+b, quad 0<a_2<e-1, \
 g e_2-e e_3=g+g d q/Q+e(1+f)>0. $
In particular $e_2>(e/g)e_3$. Eliminating the five positive weights from rows 0,2,3,4,5 gives
$ e_2 c_3 d_4(a_0 b_5+b_0 a_5)<=a_2 e_3 c_4 d_0 b_5. $ <eq-distinct-cycle>
Indeed, if the weights at $A,B,C,D,E$ are $alpha,beta,gamma,delta,epsilon$, then
$ beta>=a_5 alpha/b_5, quad delta>=(a_0+b_0 a_5/b_5)alpha/d_0, \
 epsilon<=a_2 alpha/e_2, quad gamma<=e_3 epsilon/c_3, quad delta<=c_4 gamma/d_4. $
Every divisor is strictly positive. It suffices to prove
$ e(1+b)c_3 d_4>g(e-1)c_4 d_0, $
since the preceding rate comparisons then contradict the weighted-row inequality above. In numerator form this is
$ F:=e(1+b)C_3 D_4-g(e-1)C_4 D_0>0, $ <eq-distinct-strong>
with the common positive denominator $P V_D$.

== Retaining the negative growth at B

Define
$ U=e(1+b)C_3 V_D+g(e-1)D_0 P, \
 V=e(1+b)C_3 L_i+g(e-1)D_0 S_0, \
 W=e(1+b)C_3 L_j-g(e-1)D_0 P, quad R=V+W, \
 w=(1+f)(k-1)-ell g, quad zeta=k-1-ell g, \
 v_0=1-k+ell(g+e f)=A_5+ell f(e-1). $
The guarded domain gives $U,V,v_0>0$. Three exact affine identities are
$ F=U(1+h)+V(i-j)+R j, \
 B_5=-v_0+d[zeta(i-j)+w j+ell f h], \
 (1+f)zeta=w-ell g f. $

If $w>=0$, the first certificate below gives $R>0$, hence $F>0$.
If $w<0$, put $tau=-w/(ell f)>0$. Then $zeta<0$. The strict $B_5>0$, together with $i-j>0$ and $v_0>0$, forces $h>tau j$. On the other hand $C_4>0$ gives
$ h<j-1-i S_0/P<j(1-S_0/P). $
#block(width: 100%, breakable: false)[
Consequently
$ 0<tau<1-S_0/P=1-d-e T/P<1-d. $
]
The second and third certificates below give $R+U tau>0$ throughout this necessary domain. Therefore
$ F>U+V(i-j)+(R+U tau)j>0. $
This proves the strict numerator inequality. Retaining the negative-growth inequality at $B$ is essential to this reduction: the old necessary quadratic alone did not expose the strict interval $d+tau<1$.

== Complete exact coefficient certificates

In all three recipes set $e=1+E$ with $E>0$. Unchanged coefficients retain their original strict positivity. Every displayed denominator-clearing factor is positive.

*Regime 1: $w>=0$.* Write
$ k=1+ell g/(1+f)+t, quad d=1/(1+u), quad t>=0, quad u>0. $
After substitution, $(1+f)^2(1+u)^2 R$ is an integer polynomial with *2,356 positive coefficients*. At $t=0$, *1,171 terms* remain, all positive. Thus strict positivity includes $w=0$.

*Regime 2: $w<0$, $k>=1$.* The defining equation for $tau$ gives
$ g=f tau+(1+f)(k-1)/ell. $
Put $v=g-f tau>=0$ and parameterize the strict budget by
$ g=f tau+v, quad k=1+ell v/(1+f), \
 d=x/(1+x+y), quad tau=y/(1+x+y), quad x,y>0. $
This parameterization is exhaustive: $x=d/(1-d-tau)$ and $y=tau/(1-d-tau)$. After substitution,
$ (1+f)^2(1+x+y)^3(R+U tau) $
is an integer polynomial with *4,507 positive coefficients*.

At $v=0$, equivalently $k=1$, *1,524 positive terms* remain. Hence this boundary is included with strict positivity.

*Regime 3: $w<0$, $0<k<1$.* Now $g<f tau$. Put $v=f tau/g-1>0$ and $z=1/k-1>0$. The exact inverse formulas are
$ g=f tau/(1+v), quad k=1/(1+z), \
 ell=((1+f)z(1+v))/(f tau v(1+z)), \
 d=x/(1+x+y), quad tau=y/(1+x+y), quad x,y>0. $
Before the final $d,tau$ substitution, multiply $R+U tau$ by
$ (f tau)^2 v^2(1+z)^2(1+v)^2. $
After that substitution, multiply by $(1+x+y)^4$. The resulting integer polynomial has *3,890 positive coefficients*. All variables in this regime are strictly positive, so the polynomial is strictly positive.

These recipes cover every positive $k$ and both signs of $w$. They impose no unmentioned upper bound on $a,b,c$ or on any growth rate. The coefficient checks are exact finite integer arithmetic, not sampled evaluations.

== Complete coverage and verification boundary

Fresh enumeration gives six roots for this canonical class. Complete coverage uses 21 obligations: five applications of the local theorem and sixteen arithmetic refutations, consisting of eight chart, two generic chart, and six grouped queries. All arithmetic assertions were regenerated and hash-bound, then independently replayed by Z3 and proof-checking cvc5, including three control queries. The local helper verifies the exact key, the exact ordered five-support tuple, all physical-resident facts, the seven positive-growth guards, and consistent sign records; its cached exact verifier is invoked by the dispatcher.

The exact certificate checks 47 polynomial identities, comprising five principal determinants, all thirty growth rows and twelve reduction identities, together with all 10,753 positive coefficients and both weak boundaries. An independent symbolic reconstruction matches all coefficients and verifies 43 matrix and reduction identities. Eighty malformed local-helper fixtures and eight malformed coverage manifests are rejected. The case-specific sign deductions and cone reduction above are written proofs supported by exact arithmetic; they are not presented as an end-to-end Lean formalization of this class or of the dynamical permanence bridge. The earlier rational physical fixture and mixed-sign quadratic remain valid exploratory records, without being treated as mixture or nonpermanence witnesses.
