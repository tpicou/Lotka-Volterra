= Two further eleven-interaction certificates <app-eleven>

The sign classes #raw("66290a420:602008020") and #raw("7258a0210:125800200") are qualitatively permanent. The first proof adds necessary intermediate communities to an optimizing component. The second eliminates four mixture weights and checks two exact polynomial expansions. Both use the reduction in @app-prices, with the same allowance for zero invasion rates at a departing species.

== Feasible intermediate communities

The first pattern, with rows receiving effects from columns, is
$ mat(-,0,0,0,0,+; 0,-,+,0,-,0; 0,0,-,+,0,0;
  0,0,-,-,0,-; 0,+,0,0,-,-; -,0,0,+,+,-). $
Use one-based species indices, and encode a support by the sum of its bits $2^(i-1)$. Thus $12=\{3,4\}$, $14=\{2,3,4\}$, $28=\{3,4,5\}$, $30=\{2,3,4,5\}$ and $41=\{1,4,6\}$.

Suppose feasible supports 41 and 14 belong to one strongly connected component, species 3 invades 41, and species 1 and 6 have nonpositive growth at 14. Removing resident 2 from 14 leaves the positive resident pair 3,4 unchanged: neither row receives input from species 2. This gives a feasible support 12. Its missing species 2 has growth $-A_(2 2)y_2^14>0$. Growth rows 1 and 6 also ignore species 2. Consequently $41 arrow.r 12 arrow.r 14$ are strict-gain graph edges. Both unions are proper supports. The new vertex 12 lies in the same component.

Suppose next that feasible 12 and 30 are in the component and species 2 and 5 both invade 12 strictly. The resident pair 3,4 is unaffected by these additions. After positive row scaling, the added equations are
$ u+c v=p, quad v-g u=r, quad c,g,p,r>0. $
Feasibility at 30 gives $p-c r>0$. The singleton additions are feasible: at 14 the added abundance is $u=p$, and at 28 it is $v=r$. The respective missing-species growths have signs $r+g p>0$ and $p-c r>0$. Hence both paths
$ 12 arrow.r 14 arrow.r 30, quad 12 arrow.r 28 arrow.r 30 $
lie in the same component. The condition $r>0$ is separately required; it does not follow from feasibility of 30 alone.

The optimizing price in @app-prices has value at least $beta$ at every feasible community in its component. The inserted communities therefore obey that bound even if their mixture weights vanish. These local implications supply six strengthened column exclusions. The independently regenerated enumeration has seventeen roots. Two root formulas are infeasible; fifteen grouped formulas, with twenty-nine ordinary chart cuts and the six strengthened cuts, exclude all the remaining selections. Every one of the resulting 52 arithmetic obligations passes both Z3 and proof-checking cvc5. The generator checks the displayed pattern, each endpoint membership and every required strict or weak growth sign before using an implication. Lean verifies the local pair equations, singleton invasion gains and generic insertion along a path; the pattern-specific zero entries and graph applicability are given above.

== Eliminating two four-support families

For the second pattern normalize the positive equilibrium to $bold(1)$ and each diagonal growth coefficient to $-1$. Write
$ A=mat(-1,0,0,0,-a,0; 0,-1,0,b,0,0; 0,0,-1,0,-c,-d;
  0,-e,0,-1,0,f; g,0,0,0,-1,h; 0,0,i,-j,-k,-1), quad r=-A bold(1), $
where all eleven letters are positive. This scales the algebraic growth inequalities row by row; it does not reparametrize the ecological time differently for different species.

*Lemma.* Neither $\{17,42,44,52\}$ nor $\{17,43,44,52\}$ supports a positive saturated mixture of feasible resident equilibria. Here 43 replaces 42 by adjoining species 1. No additional rooted growth signs are required.

Put
$ D_0=1+a g, quad E=1+b e, quad D_1=E+j f,
  quad D_2=1+i d+j f, quad D_3=1+i d+(i c+k)h, $
$ q=k-i, quad N_1=q E, quad N_2=i c-j e+k,
  quad N_3=(i c+k)g+j, quad X=D_1+b f q. $
The principal determinants at 17,42,43,44,52 are respectively $D_0,D_1,D_1,D_2,D_3$, all positive. Define the following growth numerators:
$ A_0=(1+d)D_0+c h, quad B=d N_1-(1+c)D_1, $
$ C=(f-1-e)D_0, quad D=(1+e)D_3+f N_3, $
$ E_1=(1+a)D_1, quad E_2=(1+a)D_2, $
$ F=a h j-D_0 (1+i d)-(i c+k)h, $
$ G=(1-g)D_1+h N_1, quad H=(g-1)D_2-h N_2,
  quad G'=D_0 D_1+h N_1, $
$ L=(1-i+j)D_0+k h, quad K=E D_2+b f N_2
  =D_2+b(e(1+i d)+f(i c+k))>0. $
Divide the following rows by their principal determinants to obtain the actual growth columns:

#text(size: 9.5pt)[
#table(columns: 7, stroke: none, inset: 4pt,
  [Support], [1], [2], [3], [4], [5], [6],
  [17], [$0$], [$(1-b)D_0$], [$A_0$], [$-C$], [$0$], [$L$],
  [42], [$E_1$], [$0$], [$-B$], [$0$], [$G$], [$0$],
  [43], [$0$], [$0$], [$-B$], [$0$], [$G'$], [$0$],
  [44], [$E_2$], [$K$], [$0$], [$0$], [$-H$], [$0$],
  [52], [$-F$], [$(1-b)D_3$], [$0$], [$D$], [$0$], [$0$])]

Divide each positive mixture weight by its principal determinant, and scale so that $v_17=1$. Species 3 and 4 imply $B,C>0$ and
$ v_T >= A_0/B, quad v_52 <= C/D, quad T in \{42,43\}. $
Species 6 gives $L<=0$, hence $i>1+j$. Species 2 gives $b>1$ because $K>0$. Species 1 gives $F>0$. Thus
$ u=f-1-e>0, quad t=i-1-j>0, quad q=k-i>0, quad w=b-1>0. $
The inequality $q>0$ follows from $B>0$. Resident feasibility also gives $D_0-h>0$ at support 17 and $D_2+N_2>0$ at support 44.

For $T=42$ and $G>0$, species 5 forces $H>0$ and $v_44>=G v_42/H$. Eliminating the weights gives
$ D A_0 (E_1 H+E_2 G)<=F C B H. $
The exact identities
$ E_1 H+E_2 G=(1+a)h W, quad
  W=D_2 N_1-D_1 N_2=i B+j e X $
and $F<a h j$ imply $D A_0 W/B<j C H$. Since $X>b f q$ and $B<d q E$, this would force
$ R_b=d E(i D A_0-j C H)+j e b f D A_0<0. $
In fact $R_b>0$. Substitute $f=1+e+u$, $i=1+j+t$, $k=i+q$, and $b=1+w$. If $0<g<=1$, set $g=1/(1+y)$, $y>=0$. The exact polynomial $(1+y)^2 R_b$ has 3,571 positive integer coefficients and contains $2e j$. If $g>=1$, put $g=1+y$. The condition $G>0$ permits $h=y D_1/(q E)+z$, $z>0$. Then $(q E)^2 R_b$ has 16,324 positive integer coefficients and contains $2e j q^2$. The displayed terms stay strictly positive at $y=0$, and both clearing factors are positive. This contradicts the required negative sign.

For $G<=0$, we have $h q E<=(g-1)D_1$, hence $g>1$. Dropping the positive $v_44$ term from species 1 still gives $D A_0 E_1<=F C B$. The strict bounds $E_1>a D_1$ and $F<a h j$ yield
$ D A_0 D_1<h j C B. $
Put $U=i c+k>j$. Use $D>f g U$, $A_0>D_0 (1+d)$, $C<f D_0$, and $B<d q E$ to obtain
$ g U(1+d)D_1<h j d q E<=j d(g-1)D_1<j d g D_1. $
This would require $U(1+d)<j d$, impossible since $U>j$.

For $T=43$, species 5 has $G'>0$, so $H>0$ and weight elimination instead gives $D A_0 E_2 G'<=F C B H$. Define
$ J=D_0 D_2+h N_2=(D_0-h)D_2+h(D_2+N_2)>0. $
The identity $E_2 G'-(E_1 H+E_2 G)=(1+a)D_1 J>0$ reduces $G>0$ to the first weight bound and its contradiction. If $G<=0$, the inequalities $H<g(1+a)D_2$, $F<a h j$ and $G'>a g D_1$ instead give $D A_0 D_1<h j C B$, whose contradiction was proved above. The lemma follows.

*Verification.* A standard-library integer polynomial checker substitutes the face coordinates into all thirty resident and growth equations, checks the five principal determinants and four comparison identities, and reconstructs both positive expansions. A separate SymPy implementation agrees coefficient by coefficient on all 19,895 terms. Lean verifies the generic weight elimination, its specialization to the 43 family, and the weaker bound $D A_0 E_1<=F C B$. Its compiled module passes a separate kernel replay. The polynomial expansions and the written inequalities above are exact verification outside Lean.

The regenerated ten-root enumeration uses this lemma seven times and uses twenty-four ordinary ratio or grouped arithmetic obligations for the rest. Both independent solvers accept every required arithmetic refutation; no provisional extreme-point constraints remain. Combining the complete enumeration with @app-prices proves permanence of the sign class. The two new proofs do not constitute an end-to-end Lean formalization of the enumeration or the ecological permanence implication.
