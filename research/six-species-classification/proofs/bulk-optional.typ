= Two optional-input families <app-bulk-optional>

The following two local exclusions close thirteen further classes. Species
indices in this appendix start at zero, and faces are bit masks. All twelve
base magnitudes in each matrix are strictly positive; the three additional
magnitudes are nonnegative. Normalize a positive equilibrium to $bold(1)$
and write $r=-M bold(1)$. The original positive speed of each growth row is
retained: a complete mean-growth inequality can be divided by that speed.
Independent row scaling is not asserted to be a common time change.

== The distinct five-community family

$ M=mat(-1,a,0,t,n,-b;0,-1,0,0,c,0;0,m,-1,0,d,e;
 0,0,-f,-1,0,-g;0,-h,-i,j,-1,0;k,0,0,ell,0,-1). $
Let $A=26$, $B=28$, $C=37$, $D=44$, $E=51$ be selected physical
equilibria. Assume the actual invasion rates $A_0,A_5,B_0,B_1,C_3,D_4,E_2$
are strictly positive. Then no strictly positive weights on these five
faces have a componentwise nonpositive mean-growth vector.

Here subscripts denote growth rates, with a minus sign absorbed when a
rate is called a loss. A saturated mixture would force the losses
$A_2,B_5,C_4,D_0,E_3$ to be strictly positive. Put
$ a_0=a+n+t, quad d_0=d+m, quad P=1+b k, quad Q=1+c h,
 quad V_D=1+ell(e f+g). $
The actual resident equations give
$ A_0>1+b, quad 0<A_2<e-1, quad E_2>(e/g)E_3,
 quad e>1, quad 0<d_0<1. $
For the coefficient calculation alone use the previous distinct-family
expressions with $a,d$ replaced by $a_0,d_0$. The old terminal loss satisfies
$ D_0^"old"-D_0=t x_3(D)>=0. $
Thus it is positive whenever the actual loss is positive. No additional
equilibrium is assumed physical. The actual $B_5$ cone also survives this
substitution: with $R=1+d(i+f j)$, $R_0=1+d_0(i+f j)$,
$ R R_0(B_5^"old"-B_5)
 =ell f m[1+h+g j+(d_0+e)(i+f j)]>=0. $
The original three coefficient regions therefore give the strict gap
$ e(1+b)C_3 D_4>g(e-1)C_4 D_0^"old"
 >=g(e-1)C_4 D_0. $
The coefficient regions include their weak boundaries and the zero values
of all three optional inputs. Their unchanged 10,753 positive coefficients
are replayed exactly. Eliminating the original positive mixture masses
would instead require
$ E_2 C_3 D_4(A_0 B_5+B_0 A_5)
 <=A_2 E_3 C_4 D_0 B_5. $
The strict source bounds and gap contradict this inequality, even before
including its positive $B_0 A_5$ summand. The accompanying complete proof
gives the resident formulas and the high- and low-region cone reductions;
the local verifier checks five determinants, thirty growth equations and
thirteen transfer identities directly from this matrix.

== The averaged family

$ M=mat(-1,0,a,0,u,-b;0,-1,v,0,0,c;0,0,-1,-d,e,0;
 0,f,g,-1,0,0;0,-h,0,-i,-1,-j;k,0,t,0,ell,-1). $
Select fixed faces 43 and 58, a nonempty subset of the terminal faces
$28,29,60$, and a nonempty source subset of either $37,39,45$ or
$37,39,53$. These are 77 distinct source/terminal families. Only selected
faces need be physical, and all selected masses are strictly positive.
There is no componentwise nonpositive weighted growth sum, without any
additional invasion-sign assumptions.

Average actual source populations and actual terminal populations within
their respective blocks, preserving each block's total mass. Set
$ D=1+b k, quad q=(k a+t)/D, quad p=(k u+ell)/D,
 quad alpha=j/c, quad T=h+alpha, quad N=T+i f,
 quad J=c N, quad C=i g+(h+i f)v. $
For the terminal mean write $x_0=Z_0>=0$, $x_2=1+X>0$,
$x_3=1+y>0$, $x_4=1+V>0$, $x_5=1-w>=0$. Its resident equations are
$ y=g X-f, quad X=-d y+e V, quad V=h-i y+j w. $
Saturation and physicality force positive source row-1 gain $G_A$, source
row-4 loss $U_A$, terminal row-1 loss $M=c w-v X-1$, and
$ X,V>0, quad w>1/c>q. $
All nonterminal faces have species 5 resident. The retained terminal row is
$ Delta=k-(t X+ell V+w)=-g_5("terminal")+k Z_0>=0, \
 (k/D)g_0("terminal")=L_0-frac(g_5("terminal"),D)>=L_0,
 quad L_0=q X+p V+w>0. $
In particular this keeps terminal 29's positive species-0 population and
does not insert an absent species-5 resident equation.

Let $B_0=g_4(43)>0$, $E=-g_2(43)$, $K=g_2(58)$ and
$I=-(k/D)g_0(58)$. Exact fixed-face comparison expressions satisfy
$ K=K_0+((d c f+e J)Delta)/(1+ell J)>=K_0>0,
 quad I=I_0-((1+p J)Delta)/(1+ell J)<=I_0. $
The saturated rows force $I,E>0$. The source estimates are
$ d f>e, quad alpha G_A>U_A. $
For sources from $37,39,45$ these follow from their actual mean row-3
inequality. For source pools containing 53, row 4 forces source 39 to be
selected. Physical source 53 bounds its mean species-4 abundance by its
own abundance. Applying that bound to an affine expression for
$alpha G_A-U_A$ gives a strictly positive endpoint. The optional $v$ term
at that endpoint is nonnegative, so the proof includes $v=0$.

Writing $L^"hat"=c L_0>1$, the exact comparison decompositions have
$ (1+ell J)K_0=K^"const"+ell c K^"hat", \
 (1+ell J)I_0=I^"const"+ell I^"hat", $
where
$ K^"const">0, quad I^"const"<0,
 quad K^"hat">d alpha f M, quad 0<I^"hat"<B_0. $
Consequently both the constant expression and the coefficient of $ell$
in the following difference are strictly positive:
$ (1+ell J)(G_A B_0 K_0 L_0-U_A E I_0 M)>0. $
This decomposition holds at the actual parameter values; it does not
treat $p,q$ as independent of $ell$. Replacing the comparison expressions
by the actual larger gains and smaller loss strengthens it. Multiplying
the saturated rows 4, 2, 0 and 1 and cancelling the original positive block
masses gives the reverse weak inequality. This contradiction proves the
local exclusion. The full source-53 endpoint calculation, nine actual face
systems and all comparison identities are supplied with the exact verifier
in #raw("continuation/bulk-2026-11-29/averaged4e/").

== Complete class coverage and verification boundary

The distinct theorem closes six canonical classes and the averaged theorem
closes seven. Five new classes have thirteen interactions, six have fourteen
and two have fifteen. Their exact keys and displayed-to-canonical
permutations are bound by the local gates. Gates require exact selected
support families, resident positivity and every stated strict gain;
containing a proved configuration is not sufficient.

Fresh scanning yields 40 distinct-family roots and 87 averaged-family
roots. Four proper-carrier roots in the latter batch are refuted by their
complete feasibility formulas before forming the retained components.
The remaining 83 averaged roots contain 2,613 nonempty support subsets:
2,557 satisfy existing finite exclusions and 56 use the new theorem.
The distinct batch has 30 local applications, 60 arithmetic selector cuts
and 40 grouped refutations. Altogether the thirteen certificates have
273 obligations: 86 analytic applications, 104 arithmetic refutations and
83 exhaustive finite checks. Every arithmetic refutation is replayed by
Z3 and proof-checking cvc5 against its exact regenerated formula.

The boundary-component theorem turns these checks into the 13 class verdicts. The source compensation in @app-bulk-four-input covers eight fourth-input relatives. Lean formalizes the local mixture inequalities for both matrix families.
