= Four optional inputs and compensated source growth <app-bulk-four-input>

The eight remaining relatives of the distinct family are settled by retaining
the source contribution before eliminating the original mixture weights.
This removes the previous restriction on the species-0 invasion rate of face 50.
All face labels below are zero-based species bit masks.

Normalize the positive equilibrium to the all-ones vector, keeping the positive
species row speeds separate. The interaction matrix is
$ M=mat(-1,a,0,t,n,-b;
         0,-1,0,0,c,0;
         0,m,-1,0,d,e;
         0,0,-f,-1,0,-g;
         0,-h,-i,j,-1,0;
         k,p,0,ell,0,-1), quad rho=-M bold(1). $
The twelve base magnitudes are positive; $m,n,t,p>=0$ may vanish independently.
Write $A=26,B=28,C=37,D=44,F=50,E=51$. A rate such as $A_0$ denotes the
actual invasion growth at the physical resident equilibrium on that face;
the loss labels below have their minus signs included in the displayed vectors:
$
 A:(A_0,0,-A_2,0,0,A_5), quad B:(B_0,B_1,0,0,0,-B_5), \
 C:(0,1-c,0,C_3,-C_4,0), quad D:(-D_0,1-c,0,0,D_4,0), \
 F:(F_0,0,F_2,-F_3,0,0), quad E:(0,0,E_2,-E_3,0,0).
$
Assume the six actual gains $A_0,A_5,B_0,B_1,C_3,D_4$ are positive. Each
selected face must be physical. For the selected lists $A,B,C,D,F$ and
$A,B,C,D,F,E$, require $F_2>0$; for $A,B,C,D,E$, require $E_2>0$.
Then no strictly positive mixture of the selected growth vectors can be
componentwise nonpositive. There is no assumed sign for $F_0$.

For the five-face $F$ list, the retained rows force $A_2,B_5,F_3,C_4>0$.
Set $Q=1+c h$, $S=i+j(f+g)$ and $q=i-j$. The resident equations give
$e>1$, $0<A_2<e-1$, $q>0$, and the compensated-source identity
$
 F_2 A_0+A_2 F_0
 = (1+b/e)(F_2+A_2)
 + (a c+n+(b/e)(d+c m))(F_2 S+A_2 q)/Q
 + t((f+g)F_2-A_2).
$
Moreover $g F_2-e F_3=g+g(d+c m)q/Q+e(1+f)>0$ and
$(f+g)F_2>A_2$. Thus the compensated source is greater than
$(e+b)F_3/g>0$. Rows 2 and 5 give lower bounds for the original $A$ and $B$
weights; substitution in row 0 forces $D_0>0$ even when $F_0<=0$.
The other rows then require
$
 G_50=F_2 C_3 D_4(A_0 B_5+B_0 A_5)
       +A_2 F_0 C_3 D_4 B_5-A_2 F_3 C_4 D_0 B_5<=0.
$

The common strict coefficient inequality is
$ H_50=(e+b)C_3 D_4-g(e-1)C_4 D_0>0. $
Here is the domain split used to prove it. Put $a_0=a+n+t$, $d_0=d+m$,
$K=k+p$, $P=1+b k$, $T=a_0 k+ell+p$, $S_0=d_0 P+e T$, and
$V_D=1+ell(e f+g)$. Replace $D_0$ by the larger formal loss
$D_0^*=D_0+t x_3(D)>0$; this makes $H_50$ smaller. Its numerator with
positive denominator $P V_D$ has the exact form
$ H^*=U(1+h)+V q+R j, quad U>0, quad V>0. $
The definitions of $U,V,R$ are obtained by expanding the literal resident
equations, and are recorded with all 64 checked identities in the supplement.

Let $omega=(1+f)(K-1)-ell g$. If $omega>=0$, an exact coefficient
certificate proves $R>0$. If $omega<0$, put $tau=-omega/(ell f)>0$.
The actual $B_5>0$ cone and physical $C,D$ imply
$ h>tau j, quad (1-d_0-tau)P-e T>0. $
Keeping the entire latter budget, two certificates for $K>=1$ and $K<1$
prove $R+U tau>0$. Consequently
$ H^*=U+V q+U(h-tau j)+(R+U tau)j>0. $
The three integer expansions contain 52,610, 86,127 and 116,840 positive
coefficients. The rational charts cover their respective domains, and
strict positivity survives every allowed zero optional input and region
boundary. The independent exact reconstruction checks all 255,577
coefficients and these weak boundaries.

The source comparison and $A_2<e-1$ now give
$G_50>(F_3 B_5/g)H_50>0$, a contradiction. For the $E$ list, the actual
equations give $A_0>1+b$ and $g E_2>e E_3$, so the same strict gap excludes
its five-row product inequality. If both $E,F$ occur, physical $E$ gives
$x_0(E)=F_0/P>0$ and
$E_2=F_2+e k x_0(E)$, $E_3=F_3+g k x_0(E)$.
When $F_3<=0$, deleting $F$ leaves a forbidden saturated $E$ mixture.
When $F_3>0$, replace its weight $phi$ by an additional $E$ weight
$phi F_3/E_3$. Row 3 is unchanged, rows 0 and 2 decrease, and the other rows
are unchanged. This again contradicts the $E$ theorem.

*Complete class use.* Fresh enumeration gives 106 rooted components for
the eight classes. The 778 obligations comprise 120 applications of this
local theorem, 32 finite exclusions and 626 arithmetic obligations, including
the 106 grouped residual refutations. Z3 and proof-checking cvc5 check every
arithmetic obligation; the public consumer reconstructs the exact formulas
and authenticated assertion subsets. Together with the 13 classes of @app-bulk-optional, these arguments certify 21 classes.

*Formal scope.* The accompanying Lean development starts with these literal
matrices, physical resident equations and original weights. It formalizes
the reusable local mixture exclusions for the distinct and averaged
families, including source 53 and the optional-zero boundaries. The final
receipt records the native kernel replay and project-origin axiom audit.
Canonical sign-key binding, finite component enumeration and the residual
solver refutations remain separately verified steps. The local results alone do not imply permanence. See @verification-methods for the family proofs and the general classification.
