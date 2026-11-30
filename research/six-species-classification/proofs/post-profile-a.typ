= Three further positive-input certificates <app-post-profile-a>

The next three certificates extend the local comparisons of
@app-distinct-five and @app-terminal60. The two extensions below concern
actual resident equilibria of the displayed matrices. A separate complete
root enumeration and selected-subset exhaustion supplies the whole-class
coverage; a match between root support sets alone is not that coverage.

For an original interaction matrix $A$ and positive equilibrium $z$, put
$ y_i=x_i/z_i, quad s_i=-A_(i i)z_i>0, quad M_(i j)=A_(i j)z_j/s_i. $
Then $M_(i i)=-1$ and the actual normalized equations are
$ dot(y)_i=s_i y_i g_i (y), quad g(y)=M(y-bold(1)). $
The positive speeds $s_i$ remain in the dynamics. Dividing a mean-growth
inequality in row $i$ by $s_i$ preserves its sign, so the algebraic mixture
exclusions apply to the original coefficients. Independent row scaling is
not being asserted to preserve trajectories through a common time change.

== A positive input into the distinct five-community cone

Take
$ M=mat(-1,a,0,0,0,-b;
  0,-1,0,0,c,0;
  0,m,-1,0,d,e;
  0,0,-f,-1,0,-g;
  0,-h,-i,j,-1,0;
  k,0,0,ell,0,-1). $
Here $a,b,c,d,e,f,g,h,i,j,k,ell>0$ and $m>=0$.
The new sign class has $m>0$. All following face masks and species indices
use this displayed order.

*Local assertion.* Let $A_*=26$, $B_*=28$, $C_*=37$, $D_*=44$ and $E_*=51$
have strictly positive resident equilibria. Require positive growth at
$(A_*,0),(A_*,5),(B_*,0),(B_*,1),(C_*,3),(D_*,4),(E_*,2)$.
There are no strictly positive weights on these five faces with all six
mean-growth rows nonpositive.

Use actual rate and loss labels $A_0,A_2,A_5,B_0,B_1,B_5,C_3,C_4,D_0,D_4,E_2,E_3$.
Their growth columns have the form
#block(width: 100%, breakable: false)[
#table(columns: 7, align: center,
  table.header([Face], [0], [1], [2], [3], [4], [5]),
  $A_*$, $A_0$, $0$, $-A_2$, $0$, $0$, $A_5$,
  $B_*$, $B_0$, $B_1$, $0$, $0$, $0$, $-B_5$,
  $C_*$, $0$, $-(c-1)$, $0$, $C_3$, $-C_4$, $0$,
  $D_*$, $-D_0$, $-(c-1)$, $0$, $0$, $D_4$, $0$,
  $E_*$, $0$, $0$, $E_2$, $-E_3$, $0$, $0$)
]
Under a hypothetical saturated mixture, rows 0, 2, 3, 4 and 5 respectively
force $D_0,A_2,E_3,C_4,B_5>0$, and row 1 forces $c>1$.

Put
$ d_0=d+m, quad P=1+b k, quad Q=1+c h, quad K=i+f j, $
$ R=1+d K, quad R_0=1+d_0 K, quad V_D=1+ell(e f+g), $
$ T=a k+ell, quad S=i+j(f+g), quad q=i-j, quad H=1+h+S. $
The five principal determinants are $Q,R,P,V_D,P Q$, all positive.
Compare the old matrix of @app-distinct-five at parameter $d_0$ and $m=0$.
For every population $x$,
$ g_2(x)-g_2^(0)(x)=m(x_1-x_4), $
and all other growth rows agree. The resident populations on $A_*,E_*$
are unchanged, since species 2 is absent. On $C_*,D_*$ both $x_1,x_4$
vanish, so their entire population and growth formulas are unchanged.
Physicality of $C_*$ therefore gives
$ (1-d_0)P>e T, quad 0<d_0<1. $
The unchanged loss at $E_*$ satisfies
$ P Q E_3=a c g k q-Q[P(1+f)+g ell], $
so $q>0$. Direct actual source identities are
$ Q A_0=(1+b)Q+a c S, quad Q A_2=(e-1)Q-(d+c m)S, $
$ g E_2-e E_3=g+g(d+c m)q/Q+e(1+f)>0. $
Consequently
$ e>1, quad A_0>1+b, quad 0<A_2<e-1, quad E_2>(e/g)E_3. $

The remaining issue is the negative row-5 growth at $B_*$. Its actual
resident equations give
$ x_2(B_*)=(1-d_0-e+d H)/R, $
$ x_3(B_*)=1+f+g-f x_2(B_*), quad x_4(B_*)=H-K x_2(B_*). $
Let $B_5^(0)$ be the formal old loss at $d_0$, using
$x_2^(0)=(1-d_0-e+d_0 H)/R_0$. This formal point need not be physical.
Since $R,R_0>0$, the exact identity
$ R R_0(B_5^(0)-B_5)=ell f m[1+h+g j+(d_0+e)K]>=0 $
shows that $B_5>0$ implies $B_5^(0)>0$ without any such physicality premise.

For completeness, the scalar coefficient argument can be read directly
from the actual loss. Define
$ v_0=1-k+ell(g+e f)=A_5+ell f(e-1)>0, $
$ zeta=k-1-ell g, quad w=(1+f)(k-1)-ell g, $
$ Z=zeta q+w j+ell f h. $
Then
$ R B_5=-v_0+d Z-ell f m, quad R_0 B_5^(0)=-v_0+d_0 Z. $
The first identity forces $Z>0$. If $w<0$, put
$tau=-w/(ell f)>0$. Now $zeta<0$, so the same identity forces
$h>tau j$. The unchanged $C_4>0$ gives
$ h<j(1-d_0-e T/P), quad d_0+tau<1. $
These are exactly the strict domain conditions needed by the two low-region
positive-coefficient certificates of @app-distinct-five. Its high-region
certificate applies when $w>=0$. Thus all three recipes apply at $d_0$,
including their $w=0$ and $k=1$ boundaries, and yield
$ e(1+b)C_3 D_4>g(e-1)C_4 D_0. $
Only that scalar conclusion is reused; the old whole local theorem is not
applied to an unverified formal community.

Eliminating the positive mixture weights from rows 0, 2, 3, 4 and 5 gives
$ E_2 C_3 D_4(A_0 B_5+B_0 A_5)<=A_2 E_3 C_4 D_0 B_5. $
Every divisor in this elimination has already been proved positive.
The source comparisons and strict gap above contradict this inequality,
proving the local assertion. $square$

The displayed-to-canonical permutation is $(0,4,2,1,3,5)$.
The canonical key is #raw("1cd50aa20:c800a000"), the ordered selected
supports are $(14,26,37,38,57)$, and the canonical positive-growth guards are
$(26,0),(26,5),(14,0),(14,4),(37,1),(38,3),(57,2)$.
The exact checker verifies 94 identities, including all five determinants,
all thirty actual growth rows and the loss-transfer identity. It also replays
the inherited 10,753 positive coefficients. An independent symbolic
reconstruction verifies 50 matrix and transfer identities. The local guard
rejects 70 malformed controls.

== The two remaining positive-input terminal-60 applications

The literal matrix of @app-averaged-extension has $a,...,l>0$ and
$m,n,p>=0$. The proof of @app-terminal60 already covers these optional
coefficients, including $p>0$; its comparisons use $d_+=d+p l$ throughout.
No new inequality or removal of a positive-loss premise is needed here.
Take $m>0,p>0$, with $n=0$ or $n>0$. The corresponding canonical keys are
#raw("663d12160:63802000") and #raw("763d12160:63802000"), with
displayed-to-canonical permutation $(1,4,2,5,0,3)$.

The original terminal choices $44,45,46$ give 49 local families.
Replacing them by $44,46,60$ gives 49 families, including 28 additional
ones, hence 77 families in the union. Each family selects a nonempty subset
of sources $7,15,23$, both fixed faces $27,57$, and a nonempty allowed
terminal subset. Every selected resident population is positive.
The terminal-60 proof retains the actual difference
$x_4(57)-x_4(C)>0$ and derives both strict product inequalities from the
actual resident equations. The exact gate binds these premises to each
literal optional-coefficient pattern and its permutation. The exact audit
checks 117 local identities; a separate independent reconstruction checks
82 identities, including 34 resident-numerator identities and all nine
positive determinant signs. The guard rejects 5,380 malformed controls.

== Complete coverage and verification scope

Fresh root enumeration and exact selected-subset exhaustion give the
following finite obligations. An analytic application is a guarded use of
the written local theorem; an arithmetic obligation is a regenerated query
whose selected assertions are independently refuted by Z3 and proof-checking cvc5.

#block(width: 100%, breakable: false)[
#table(columns: (2.7fr, 0.7fr, 0.7fr, 0.85fr, 0.9fr, 0.85fr), align: center,
  table.header([Canonical key], [Arcs], [Roots], [Analytic], [Arithmetic], [Total]),
  raw("1cd50aa20:c800a000"), [13], [6], [5], [16], [21],
  raw("663d12160:63802000"), [14], [12], [12], [12], [24],
  raw("763d12160:63802000"), [15], [15], [12], [15], [27],
  [Total], [], [33], [29], [43], [72])
]

The sixteen arithmetic obligations for the first key consist of eight
chart, two generic-chart and six grouped queries; they reduce to twelve
distinct query texts. The two terminal-60 certificates contribute 27
distinct grouped queries, giving 39 distinct arithmetic queries overall.
Every grouped query excludes exactly the already certified selections
and exhausts the remaining positive-mass possibilities within its root.
The verification includes solver controls and malformed-root controls.
The supplemental distinct-five replay records the actual imported solver
paths, authenticates the independent local review and the preserved first
replay, and checks all twelve selected queries anew with matching runtime
inventories before and after execution.

Together with the stated boundary-component argument, the complete
certificates establish the qualitative-permanence verdicts for these three
classes. Their private complete replays and publication/census integration
are recorded separately; no census count is inferred from the local
theorems alone. The proofs in this appendix are written arguments supported
by exact symbolic checks and independently replayed finite arithmetic.
They are not end-to-end Lean formalizations of these three classes.
The separate unconditional Profile A Lean theorem remains the completed
result established earlier; its verification scope is not silently
transferred to these new sign patterns.
