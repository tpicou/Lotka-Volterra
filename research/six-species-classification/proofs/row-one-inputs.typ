= Two additional positive inputs in the row-five family <app-row-one-inputs>

The row-five comparison in @app-row-five-compensation extends to two further positive inputs. Normalize the positive full equilibrium to $bold(1)$ and the diagonal to $-1$, and write
$ B=mat(-1,a,0,b,0,ell;
 -c,-1,0,p,q,t;
 -d,0,-1,-f,0,0;
 -g,0,h,-1,-i,-m;
 0,0,0,j,-1,-k;
 0,0,0,0,l,-1), quad r=-B bold(1). $
Here $a,b,c,f,g,h,i,j,k,l>0$ and $d,t,ell,m,p,q>=0$. The occupied family contains $13,28$, a nonempty subset of $56,58$, and a nonempty subset of $3,7,11$ containing $3$ or $11$. There are seventeen such families with at most six supports. Every occupied support is assumed to have strictly positive resident populations. We prove that no strictly positive weighting of its growth vectors is componentwise nonpositive. No additional invasion-sign hypothesis is required, and every optional-zero boundary is included.

== Actual populations and growth rows

Put
$ D_0=1+a c, quad Q=g+h d, quad L=1+h f, quad D_1=L+b Q, \
 D_2=L+i j, quad B_3=1+k l, quad D_3=B_3+i j+m l j, \
 D_11=D_0+g(b+a p), quad R_0=1+c-t-q, quad C=j-k-1, quad D=l-1. $
The principal determinants at $3,7,11,13,28,56,58$ are respectively $D_0,D_0,D_11,D_1,D_2,D_3,D_3$, all strictly positive. At support 13, let
$ X=(i+m+(a+ell)Q)/D_1>0, quad x=1-a-ell+b X>0, \
 y=1+d-d x-f X>0, quad F=c x-R_0-p X, quad G=1+k+j X>0. $
Its residents are $(x,y,1+X)$. For support 28 and the terminal block, define
$ Y=(Q+m-i k)/D_2, quad H=a+ell-1-b Y, \
 w_28=1+k+j Y>0, quad J=B_3+l j Y, quad I_28=R_0+p Y+q w_28, \
 z=B_3(g-h)/D_3, quad v=1+l j(g-h)/D_3>0, \
 w=1+j(g-h)/D_3>0, quad K=1-a+b z+ell(v-1), \
 M=f z-(1+d), quad I_T=R_0+p z+q w+t v. $
Support 28 has residents $(1+d-f Y,1+Y,w_28)$ on species $2,3,4$. The residents at 56 are $(1+z,w,v)$ on species $3,4,5$. Support 58 adds species 1 with population $I_T$ and leaves this terminal block unchanged.

For sources 3 and 7, put
$ theta=(b+ell+a(t+p+q))/D_0, quad u=1-theta>0, \
 r_1=R_0-p-c u>0, quad A=1+f+d theta>0, \
 B_v=h-i-m-1-g theta, quad E=h A-B_v=1+h f+i+m+Q theta>0. $
Source 3 has residents $(u,r_1)$; source 7 additionally has resident $A$ on species 2. For source 11, put
$ sigma=(D_0(h-i-m)-g(ell+a(t+q)))/D_11, \
 theta_11=((b+a p)(h-i-m)+ell+a(t+q))/D_11, \
 u_11=1-theta_11>0, quad r_11=R_0-p sigma-c u_11>0, \
 A_11=1+f sigma+d theta_11, quad C_11=j sigma-k-1. $
Its residents are $(u_11,r_11,1-sigma)$. The complete growth table is
#block(breakable: false)[
#table(columns: 7, align: center,
 table.header([Support], [Row 0], [Row 1], [Row 2], [Row 3], [Row 4], [Row 5]),
 $3$, $0$, $0$, $A$, $-B_v$, $-C$, $-D$,
 $7$, $0$, $0$, $0$, $E$, $-C$, $-D$,
 $11$, $0$, $0$, $A_11$, $0$, $-C_11$, $-D$,
 $13$, $0$, $-F$, $0$, $0$, $G$, $-D$,
 $28$, $-H$, $I_28$, $0$, $0$, $0$, $J$,
 $56$, $K$, $I_T$, $-M$, $0$, $0$, $0$,
 $58$, $K+a I_T$, $0$, $-M$, $0$, $0$, $0$)
]

== The changed sign order

Suppose a positive saturated weighting exists. Physical source 11 gives
$ D_11(1-sigma)=-D_0 B_v>0. $
Thus $B_v<0$, and row 3 excludes every family containing 11 together with 3 or 7. In the source 3 branch, row 3 gives $B_v>=0$, hence $h>i+m$, while row 4 gives $C>0$.

In the source 11 branch, row 4 gives $C_11>0$, so $sigma>0$; physical residency gives $sigma<1$. The exact identities
$ D_0 theta_11=(b+a p)sigma+ell+a(t+q), \
 h-i-m=g theta_11+sigma $
then give $theta_11>0$, $h>i+m$ and $A_11>0$. In both alternatives row 2 now forces $M>0$. This step precedes any use of row 1. It gives $z>0$, $g>h$, and $Q>=g>h>i+m$.

The physical source coordinates give
$ R_0=r_1+c u+p>0 quad "or" quad R_0=r_11+c u_11+p sigma>0. $
Consequently $I_T>0$. The middle growth $I_28$ is also positive. At source 3 this follows from
$ I_28=r_1+c u+p(1+Y)+q w_28>0, $
using the actual resident $1+Y>0$. At source 11 the necessary comparison is
$ D_2(sigma+Y)=h A_11+Q u_11+i C_11>0. $
Hence
$ I_28=r_11+c u_11+p(sigma+Y)+q w_28>0. $
Neither calculation assumes $Y>=0$.

Row 1, with mandatory support 28, now forces $F>0$. The exact source separations
$ c(x-u)-F=r_1+p(1+X)>0, \
 c(x-u_11)-F=r_11+p(sigma+X)>0 $
give $x>u$ or $x>u_11$, respectively. These are the new positive-input comparisons needed in the source part of @app-row-five-compensation.

== Resident comparisons and the strict product gap

The actual resident equations give
$ f(z-X)=M+y+d x>0, \
 K=x+b(z-X)+ell v>0, \
 f K-b M=f x+b y+b d x+f ell v>0. $
Row 0 therefore forces $H>0$, including when only terminal 58 is selected. Put $Z=X-Y$. Since $H=b Z-x$, we have $Z>0$ and $H<b Z$. First establish
$ D_2 J=B_3 L+i j+l j(Q+m)>0; $
row 5 then forces $D=l-1>0$. The remaining exact comparisons are
$ i G-D_2 Z=Q x>0, \
 D_2 J-i j D=B_3 L+2i j+l j(Q+m-i)>0. $
Every sign on the right has already been established. Thus
$ i(G J-D j Z)=Z(D_2 J-i j D)+Q x J>0. $
Combining $G J>D j Z$, $f K>b M$, and $b Z>H$ yields
$ f G J K>D j H M. $
The source comparisons are
$ E-h f(1+X)=Q(x-u)+1+X>0, \
 A_11-f(sigma+X)=y+d(x-u_11)>0, \
 G+C=j(1+X), quad G+C_11=j(sigma+X). $
Each strict gap retains a positive term when any optional coefficient vanishes.

== Elimination of the positive weights

For source 3, normalize its weight to one. Write $eta>=0$ for optional source 7, $beta,gamma>0$ for supports 13 and 28, and $omega>0$ for the sum of terminal weights. The additional $a I_T$ contribution at 58 is positive, so the growth inequalities imply
$ A<=M omega, quad K omega<=H gamma, \
 J gamma<=D(1+eta+beta), quad G beta<=C(1+eta), \
 E eta<=B_v, quad E+B_v=h A. $
Therefore $E(1+eta)<=h A$. Substitution gives
$ E G J K<=D h H M(G+C)=D h H M j(1+X), $
contradicting $f G J K>D j H M$ and $E>h f(1+X)$.

For source 11 alone, normalize its weight to one. The same rows yield
$ A_11 G J K<=D H M(G+C_11)=D H M j(sigma+X), $
contradicting the strict product bound and $A_11>f(sigma+X)$. This proves the local theorem, including the weak source boundary $B_v=0$.

== Exact verification and scope

The verifier reconstructs seven principal determinants and all forty-two growth equations from the literal matrix, and checks twenty-five further polynomial identities, for seventy-four exact checks. A separate SymPy reconstruction checks the seven determinants, all twenty-one resident coordinates by Cramer's rule, all forty-two growth equations, and twenty-four scalar identities. Its independent gate audit accepts all $64 times 17=1088$ intended profile/family combinations and rejects removed resident and scope hypotheses, incorrect families, conflicting flags, wrong keys, and malformed records.

The theorem permits all sixty-four zero/positive profiles of $d,t,ell,m,p,q$. This is a coefficient-family statement; global classification additionally requires complete fresh-root coverage and exact replay of the remaining arithmetic obligations. The concrete theorem uses actual resident equilibria throughout, and does not assert an end-to-end formalization of the boundary-dynamical bridge.

Complete fresh coverage now settles twenty-two previously open classes in this family. Their 363 roots require 1,281 obligations: 918 guarded local applications and 363 arithmetic refutations checked by Z3 and proof-checking cvc5. Each actual source/terminal selector used in these certificates lies in the proved family; other communities in the scanner components are handled by the exact arithmetic coverage.

Allow one further optional positive entry $e$ at $(2,1)$. The earlier population-compensation theorem covers the eight profiles with $e>0$ and $p=q=t=0$; the present theorem, together with the inherited certificates, covers all sixty-four profiles with $e=0$. If $e>0$ and $p>0$, the directed cycle $1 arrow.r 2 arrow.r 3 arrow.r 1$ is positive. With $q>0$ use $1 arrow.r 2 arrow.r 3 arrow.r 4 arrow.r 1$; with $t>0$ use $1 arrow.r 2 arrow.r 3 arrow.r 4 arrow.r 5 arrow.r 1$. Thus the exact qualitative-permanence rule in this seven-optional-entry template is
$ e(p+q+t)=0. $
All 128 literal zero/positive profiles have distinct canonical keys. Seventy-two are permanent and fifty-six fail the necessary cycle condition. Fifty of the positive profiles were already classified, and twenty-two are new here. The independent finite audit checks every literal profile, its cycle condition and both classifier decision paths; these family totals do not count 128 new classes in the global census.
