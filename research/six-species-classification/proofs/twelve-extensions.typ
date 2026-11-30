= Eight twelve-interaction extensions <app-twelve>

The local arguments in @app-eleven and @app-five extend to eight further sign classes. An additional interaction is checked in the equations below; permanence is not assumed to be monotone under adding an edge. As before, positive full equilibria and diagonal growth coefficients are normalized to $bold(1)$ and $-1$.

== Additional inhibition of species 2 by species 6

In the coordinates of @app-five, add $B_(2 6)=-ell$, $ell>=0$. The twelve-interaction class is #raw("76c890220:704000220"), obtained by interchanging species 2 and 3. Keep the five growth-sign assumptions of that appendix, evaluated for the extended matrix, and put
$ h'=h+g ell, quad Q=1+b g, quad D_B=Q+k h', quad I=i-j. $
The face formulas at 12,28,41,49 are unchanged in the five mean-growth rows 1,3,4,5,6. At 50 the resident numerators, divided by $D_B$, become
$ x_2:D_B+(b h-ell)I, quad x_5:D_B-h'I, quad x_6:D_B+Q I. $
The omitted-growth numerators are still $J,(1-c)D_B,K$, now with
$ J=D_B+a I Q, quad K=(1+d)D_B-(e h'+f Q)I. $
The species-2 growth numerator at 49 becomes $D_A-b M+ell W$, where $M=h j-g P$ and $W=j+k g$. Consequently the required nonpositive growth implies
$ M>0, quad b>=b_0=(D_A+ell W)/M. $
The weight elimination, positive clearing factors and identity $N=T^2(N_0+T N_1)$ remain valid. In the transformed expressions replace only
$ K_0=D_B/c-(q h'+p Q)I, quad L_0=H_0 D_B-K_0 D_A. $
The quantities $G_0,V_0,H_0,F_c,F_0,E,M,D_A,R_1$ are unchanged. In particular $N_0>0$, so saturation requires $N_1<0$.

At the shifted lower bound for $b$ one has
$ Q=h'W/M, quad D_B=h'(W+k M)/M, quad
  J=h'j R_1/M, quad L_0=h'i R_1 E/M, $
and therefore
$ N_1 (b_0)=(h'j R_1)/M
  (G_0 V_0 H_0-(c-1)(a-1)i E L rho)>0. $
The bracket is exactly the strictly positive bracket proved in @app-five. The slope of $N_1$ in $b$ is also unchanged: the respective derivatives of $D_B,Q,K_0$ are $g,g,g/c-p g I$. Hence the same strict slope inequality gives $N_1 (b)>=N_1 (b_0)>0$, the required contradiction. At 14 the resident species-2 population is now $1+b+ell$. Removing it preserves rows 1,3,4,6 and decreases row 5 by $g(1+b+ell)>0$, so the two variants containing 14 are covered as well.

There is also a short infeasibility test independent of mixture weights. Positive resident equilibria at both 30 and 49 cannot coexist with $lambda_2 (49)<=0$. Positivity of the species-6 resident at 49 gives $0<W<D_A$, whereas positivity of the species-2 resident at 30 requires
$ x_2 (30)=(Q+ell-b h)/Q>0. $
But the weak invasion assumption and the exact identity
$ (b h-ell)W-b g D_A=b M-ell W $
give $(b h-ell)W>=Q D_A$, hence $b h-ell>Q$, a contradiction. The root checker uses this implication only when both faces are physically feasible and the weak growth sign is present. It cannot omit a root merely by inserting an unproved face.

== Additional benefit to species 1 from species 6

In the four-support matrix of @app-eleven, add $A_(1 6)=ell>0$, so $r_1=1+a-ell$. Its canonical class is #raw("7a6850808:a6800008"). The displayed species map to canonical species $(3,1,2,4,5,6)$. Retain all notation of that appendix and define
$ A'_0=A_0+c g ell, quad E'_1=E_1+ell N_1,
  quad E'_2=E_2+ell N_2, quad F'=F-ell N_3, $
$ G'=G+g E'_1, quad Z=(1+a)h+ell(g-1), quad
  W=i B+j e X, quad J'=D_0 D_2+(h+g ell)N_2. $
Faces 42,44,52 have unchanged residents. The resident numerators at 17 become $D_0+a h-ell$ and $D_0-h-g ell$; at 43 the species-1 numerator becomes $E'_1$. The changed growth numerators are $A'_0$ and
$ L'=(1-i+j)D_0+k(h+g ell) $
for species 3 and 6 at 17, and $E'_1,E'_2,-F'$ for species 1 at 42,44,52. Other entries used below are unchanged.

*Four-support exclusion.* The families $\{17,42,44,52\}$ and $\{17,43,44,52\}$ admit no positive saturated mixture. For the first family impose the additional guard $lambda_1 (44)>0$, equivalently $E'_2>0$. The second family needs no additional guard. The original row arguments still give $B,C>0$, $i>1+j$, $b>1$ and $q=k-i>0$. Thus $A'_0>A_0>0$ and $E'_1>E_1>0$. Feasibility gives $D_0-h-g ell>0$ and $D_2+N_2>0$.

The replacement identities are
$ E'_1 H+E'_2 G=Z W, $
$ j Z-F'=j h+D_0 (1+i d)+(i c+k)h+ell g(i c+k+j)>0, $
$ G'=D_0 D_1+(h+g ell)N_1>0, $
$ E'_2 G'-(E'_1 H+E'_2 G)=E'_1 J'>0, $
$ J'=(D_0-h-g ell)D_2+(h+g ell)(D_2+N_2)>0. $
For the 42 family, the guard and row 1 imply $F'>0$. For the 43 family, row 5 gives $H>0$; since $J'=g E'_2-H>0$, one obtains $E'_2>0$ and then $F'>0$ without the guard.

If $G>0$, the same weight elimination yields
$ D A'_0 (E'_1 H+E'_2 G)<=F' C B H $
for the 42 family. The 43 family implies the same strict bound by the positive comparison above. Since $j Z>F'>0$, both imply
$ D A_0 W<D A'_0 W<j C B H. $
This forces the original $R_b<0$, contradicting its positive polynomial certificate in @app-eleven. If $G<=0$ in the 42 family, drop the positive row-1 term at 44 to obtain $D A'_0 E'_1<=F' C B$. Since $E'_1>E_1>a D_1$ and $F'<F<a h j$, this gives $D A_0 D_1<h j C B$, already contradicted there. In the 43 family the necessary inequality is $D A'_0 E'_2 G'<=F' C B H$. The bounds $H<g E'_2$ and $G'>a g D_1$ give the same contradiction.

*Adding support 21.* Either family may additionally include 21. The resident species 1 and 5 at 21 agree with 17, and its species-3 numerator is $A'_0$. Its omitted growths agree with 17 except that species 3 is resident and the species-6 numerator is
$ overline(A)=(1+i d+j)D_0+(i c+k)(h+g ell)>0,
  quad L'+i A'_0=overline(A). $
After dividing weights by the corresponding principal determinants, write the weights at 17 and 21 as $v_17,v_21$ and set $m=v_17+v_21$. Row 6 gives
$ L'v_17+overline(A)v_21<=0,
  quad A'_0 v_17>=overline(A)m/i. $
It also forces $L'<0$, so $i>1+j$ still follows. The two columns therefore have an effective species-3 gain at least
$ A_("eff")=overline(A)/i $
per unit combined mass; every other used mean row agrees. The four-column argument applies with $A'_0$ replaced by $A_("eff")$, retaining the same guard for the family containing 42.

For $G>0$ it forces
$ R(A_("eff"))<0, quad
  R(A)=d E(i D A-j C H)+j e b f D A. $
This expression is strictly increasing in $A$, and
$ A_("eff")>=overline(A)_0/i, quad
  overline(A)_0=(1+i d+j)D_0+(i c+k)h. $
The polynomial
$ Pi=i R(overline(A)_0/i)
  =i d E(D overline(A)_0-j C H)+j e b f D overline(A)_0 $
is strictly positive. Substitute $b=1+w$, $f=1+e+u$, $i=1+j+t$, $k=i+q$ with all new variables positive. For $0<g<=1$, setting $g=1/(1+y)$ gives 7,148 positive integer coefficients after multiplication by $(1+y)^2$. For $g>=1$, set $g=1+y$ and $h=y D_1/(q E)+z$, with $z>0$ supplied by $G>0$; multiplication by $(q E)^2$ gives 32,656 positive integer coefficients. The respective terms $2e j$ and $2e j q^2$ preserve strictness at $y=0$. Thus $R(A_("eff"))>=Pi/i>0$, a contradiction.

For $G<=0$ the row-1 comparisons instead give $D A_("eff") D_1<h j C B$. Put $U=i c+k>j$. Since $D>f g U$, $A_("eff")>d D_0$, $C<f D_0$ and $B<d q E$, this implies
$ g U D_1<h j q E<=j(g-1)D_1<j g D_1, $
where $G<=0$ gives $h q E<=(g-1)D_1$ and hence $g>1$. The result $U<j$ is impossible. This proves both five-support variants.

== Guarded intermediate communities and complete coverage

Six further classes use the intermediate-community arguments of @app-eleven. The generator checks cycle admissibility, ensuring nonsingularity of every principal resident block and equality of the unaffected base populations. Before removing a nonfeeding resident or inserting a pair, it checks all required zero entries, endpoint feasibility, strict gains, weak losses and proper unions, including both singleton gains. Iteration therefore inserts only feasible communities in the optimizing component, preserving its price bound.

The classes #raw("3668b0220:304080020"), #raw("666892220:600090020"), #raw("6a4851c08:600050c00") and #raw("6e290a420:682008020") each have seventeen regenerated roots, two separately refuted as infeasible; 52 independently replayed arithmetic obligations cover every root and selection. The classes #raw("723862408:600060400") and #raw("766908420:700100420") have fifteen and nineteen roots, respectively, none omitted, and require 33 and 54 arithmetic obligations. Their proofs use the same guarded rules without a new analytic lemma.

The analytic helpers check the changed face equations, growth numerators and determinants by exact integer polynomial arithmetic; independent SymPy expansion matches all 39,804 coefficients. Complete root and selector enumeration accompanies hash-bound arithmetic refutations in Z3 and proof-checking cvc5. Lean verifies the supporting weight-elimination and insertion lemmas; the full ecological implication and positive inequalities above are verified by the written arguments and exact computations.
