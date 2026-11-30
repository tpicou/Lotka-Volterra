= A row-five comparison and a closed optional-interaction family <app-row-five-compensation>

The preceding population-compensation theorem allows the entry $(2,1)$ to be positive. A complementary theorem allows a positive entry at $(1,5)$ instead. Normalize the positive full equilibrium and diagonal as before, and write
$ B=mat(-1,a,0,b,0,ell;
 -c,-1,0,0,0,t;
 -d,0,-1,-f,0,0;
 -g,0,h,-1,-i,-m;
 0,0,0,j,-1,-k;
 0,0,0,0,l,-1), quad r=-B bold(1). $
Here $a,b,c,f,g,h,i,j,k,l>0$ and $d,t,ell,m>=0$. The allowed occupied families contain $13,28$, a nonempty subset of $56,58$, and a nonempty subset of $3,7,11$ containing $3$ or $11$. There are seventeen such families with at most six supports. All occupied supports have positive resident equilibria. The conclusion is that no positive weighting of the occupied growth vectors is nonpositive in every row. No additional invasion-sign guard is required.

== Actual face quantities

Put
$ q=g+h d, quad L=1+h f, quad D_0=1+a c, quad D_1=L+b q, \
 D_2=L+i j, quad B_3=1+k l, quad D_3=B_3+i j+m l j, quad D_11=D_0+b g, \
 I_0=1+c-t, quad k_1=1+k, quad C=j-k_1, quad D=l-1. $
The positive principal determinants at supports $3,7,11,13,28,56,58$ are respectively $D_0,D_0,D_11,D_1,D_2,D_3,D_3$. At support 13 define
$ X=(i+m+q(a+ell))/D_1>0, quad x=1-a-ell+b X>0, \
 y=1+d-d x-f X>0, quad F=c x-I_0, quad G=k_1+j X>0. $
Thus $(x,y,1+X)$ is its resident population. At support 28 and the common terminal resident block define
$ Y=(q+m-i k)/D_2, quad H=a+ell-1-b Y, quad J=B_3+l j Y, \
 z=B_3(g-h)/D_3, quad v=1+l j(g-h)/D_3>0, \
 K=1-a+b z+ell(v-1), quad M=f z-(1+d), quad I_56=I_0+t v. $
The terminal block has populations $(1+z,1+j z/B_3,v)$ on species $3,4,5$. Support 58 adds population $I_56$ at species 1 and leaves that block unchanged.

At sources 3 and 7 set
$ theta=(b+ell+a t)/D_0, quad u=1-theta>0, quad r_1=I_0-c u>0, \
 A=1+f+d theta>0, quad B_v=h-i-m-1-g theta, \
 E=h A-B_v=h f+i+m+1+q theta>0. $
For source 11 set
$ sigma=(D_0(h-i-m)-g ell-g a t)/D_11, \
 theta_11=(b(h-i-m)+ell+a t)/D_11, quad u_11=1-theta_11>0, \
 r_11=I_0-c u_11>0, quad A_11=1+f sigma+d theta_11, quad C_11=j sigma-k_1. $
Its resident populations are $(u_11,r_11,1-sigma)$. The complete growth dictionary is
#block(breakable: false)[
#table(columns: 7, align: center,
 table.header([Support], [Row 0], [Row 1], [Row 2], [Row 3], [Row 4], [Row 5]),
 $3$, $0$, $0$, $A$, $-B_v$, $-C$, $-D$,
 $7$, $0$, $0$, $0$, $E$, $-C$, $-D$,
 $11$, $0$, $0$, $A_11$, $0$, $-C_11$, $-D$,
 $13$, $0$, $-F$, $0$, $0$, $G$, $-D$,
 $28$, $-H$, $I_0$, $0$, $0$, $0$, $J$,
 $56$, $K$, $I_56$, $-M$, $0$, $0$, $0$,
 $58$, $K+a I_56$, $0$, $-M$, $0$, $0$, $0$)
]

== Signs forced by a hypothetical saturated mixture

Physical support 11 gives $1-sigma=-D_0 B_v/D_11>0$, hence $B_v<0$. Row 3 therefore excludes every source family containing 11 and either 3 or 7. In either remaining source alternative, its physical coordinates imply $I_0=c u+r_1>0$ (using $u_11,r_11$ in the second case), hence $I_56>0$. Row 1, with mandatory support 28, forces $F>0$ and $x>u$ or $x>u_11$.

For source 3 with optional 7, row 3 gives $B_v>=0$, hence $h>i+m$, and row 4 gives $C>0$. For source 11, row 4 gives $C_11>0$, hence $sigma>0$. Its physical resident gives $sigma<1$. Moreover,
$ theta_11=(b sigma+ell+a t)/D_0>0, quad h-i-m=g theta_11+sigma>0. $
Consequently $A_11>0$ and $h>i+m$ in both alternatives. Row 2 forces $M>0$, hence $z>0$, $g>h$ and $q>=g>h>i+m$.

The exact population identities give
$ f(z-X)=M+y+d x>0, \
 K=x+b(z-X)+ell v>0, \
 f K-b M=f x+b y+b d x+f ell v>0. $
Row 0 now forces $H>0$, even if only terminal 58 is occupied. With $Z=X-Y$, the identity $H=b Z-x$ gives $Z>0$ and $H<b Z$. The order of the next deductions matters:
$ D_2 J=B_3 L+i j+l j(q+m)>0 $
first proves $J>0$; row 5 then forces $D=l-1>0$.

== Strict product comparison and elimination of the weights

The two exact identities
$ i G-D_2 Z=q x>0, \
 D_2 J-i j D=B_3 L+2i j+l j(q+m-i)>0 $
imply
$ i(G J-D j Z)=Z(D_2 J-i j D)+q x J>0. $
Together with $f K>b M$ and $H<b Z$, this proves the strict product bound
$ f G J K>D j H M. $
The source comparisons are
$ E-h f(1+X)=q(x-u)+1+X>0, \
 A_11-f(sigma+X)=y+d(x-u_11)>0, \
 G+C=j(1+X), quad G+C_11=j(sigma+X). $
All strict terms survive every optional-zero boundary.

Normalize the weight of source 3 to one. Write $eta>=0$ for the weight of optional source 7, and $beta,gamma,omega>0$ for the weights at 13, 28 and the combined terminals. The six growth-row inequalities imply
$ A<=M omega, quad H gamma>=K omega, quad J gamma<=D(1+eta+beta), \
 G beta<=C(1+eta), quad E eta<=B_v, quad E+B_v=h A. $
Thus $E(1+eta)<=h A$. Substitution into the preceding positive inequalities and cancellation of $A$ gives
$ E G J K<=D h H M(G+C)=D h H M j(1+X). $
This contradicts $f G J K>D j H M$ and $E>h f(1+X)$. For source 11 alone the corresponding elimination gives
$ A_11 G J K<=D H M(G+C_11)=D H M j(sigma+X), $
contradicting the same product bound and $A_11>f(sigma+X)$. A positive fraction of terminal 58 only strengthens row 0. This proves the full local assertion.

== Complete certificates and the optional family

The new row-five theorem yields complete class certificates for the following four keys. Each obligation is either a guarded local analytic exclusion or an exact arithmetic refutation reconstructed from fresh roots.
#table(columns: (2fr, 0.6fr, 0.6fr, 0.8fr, 1fr), align: center,
 table.header([Canonical key], [Arcs], [Roots], [Obligations], [Analytic / arithmetic]),
 raw("66390a420:63808000"), [12], [12], [57], [45 / 12],
 raw("5635a8420:63120000"), [13], [18], [63], [45 / 18],
 raw("5639a8420:63920000"), [13], [12], [57], [45 / 12],
 raw("74e4f0408:5024d0000"), [14], [20], [65], [45 / 20])
The preceding population-compensation theorem also settles five more specializations without changing its algebra: #raw("36c8b0260:648a0000"), #raw("563d28460:63920000"), #raw("5a3d28810:a3920000"), #raw("663918460:63808000"), and #raw("663928460:63828000"). They contribute 55 fresh roots and 146 obligations, with 91 analytic applications and 55 arithmetic refutations. These nine new cases together contribute 117 roots and 388 obligations.

Allow the five optional entries $-d$ at $(2,0)$, $+e$ at $(2,1)$, $+t$ at $(1,5)$, $+ell$ at $(0,5)$ and $-m$ at $(3,5)$ to vanish or retain their indicated sign. The preceding theorem covers all sixteen choices with $t=0$; this theorem covers all sixteen with $e=0$. Their intersection has eight choices. All twenty-four distinct canonical classes in the union now have complete positive certificates: fifteen inherited and nine new here. The other eight choices have $e,t>0$ and the all-positive directed cycle $1 arrow.r 2 arrow.r 3 arrow.r 4 arrow.r 5 arrow.r 1$. The necessary cycle condition rejects them. Thus, within this fixed-sign, optional-zero template, qualitative permanence is equivalent to $e t=0$. These family totals do not add twenty-four new cases to the global census.

The exact row-five verifier checks seventy polynomial identities: seven determinants, all forty-two face equations and twenty-one comparison identities. An independent symbolic reconstruction agrees; all sixteen canonical bindings are checked against the labelled matrices. The prior theorem retains its sixty-seven exact identities. Both complete packages reconstruct their arithmetic obligations from fresh roots and replay them with Z3 and independently proof-checking cvc5, with satisfiability controls.

Lean's #raw("RowFiveCompensation") proves four generic implications: the resident product gap, the terminal product gap, the source-cycle bound and the weighted-cycle contradiction. The module passes fresh kernel replay, an integrated root build and the transitive standard-axiom audit. Concrete face formulas, case-specific sign deductions, guard applicability and the dynamical permanence bridge are not claimed to be an end-to-end Lean classification proof.
