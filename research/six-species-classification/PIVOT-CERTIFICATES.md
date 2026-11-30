# The five-species classification and the Schur tests

For a negative-diagonal Lotka–Volterra sign pattern on five species satisfying (C1) and (C2), qualitative permanence holds exactly when the pattern contains none of the four Beldiman–Halanay motifs. The independent proof here combines the positive certificates in the census with the published attracting cycles for the four motifs. The count is 211,555 admissible permanent classes and 603 admissible nonpermanent classes up to relabelling. This establishes the assertion of their Theorem 6.2(a) without relying on the companion paper announced there. [Beldiman and Halanay, §6](https://arxiv.org/html/2610.38374v3#S6)

## Comparing two face equilibria

Write \(x^S\) for the unique *formal* equilibrium on basis \(S\). Its coordinates vanish outside \(S\) and the rates \(\lambda_i(S)=r_i+(Ax^S)_i\) vanish for \(i\in S\). Some coordinates of a formal equilibrium can be negative. This causes no issue for the identities below. Put \(D_S=\det(-A_{SS})>0\). The bordered-minor expressions in the solver give \(D_S\lambda_i(S)\) if \(i\notin S\), and \(D_S x^S_i\) by using the numerator indexed by \(S\setminus\{i\},i\) if \(i\in S\). [Numerator construction](INVASION-SMT.md)

Take two bases \(S,T\), their intersection \(H\), and \(C=A/A_{HH}\), the Schur complement. For \(i\notin H\), subtracting the equilibrium equations on \(H\) gives
\[
 \lambda_i(T)-\lambda_i(S)=
 \sum_{j\in T\setminus S}C_{ij}x^T_j
 -\sum_{j\in S\setminus T}C_{ij}x^S_j.
\]
For \(i\in H\) the identical formula holds with \(x_i^T-x_i^S\) on the left and coefficients \(-[A_{HH}^{-1}A_{Hj}]_i\) on the right. Their signs are those of the Schur entries \(C'_{ij}\) for \(H\setminus\{i\}\), since \(-C'_{ii}>0\).

The sign of \(C_{ij}\) is determined if every simple directed \(j\)-to-\(i\) path through \(H\) has the same sign. These path products have positive weights given by complementary principal minors. With no such path \(C_{ij}=0\). The stronger test also handles opposite path signs. Grouping the invasion numerator \(D_H\lambda_i(H)\) by its positive equilibrium coordinate \(x^*_j\) gives \(-D_HC_{ij}x^*_j\). Thus the sign of the coefficient can be read directly from this group of lifted linear terms. The solver checks every support comparison for which all summands have the same weak sign, including strict changes when a summand is strict. Only the signs of quantities with different denominators are compared.

The `pivot-sign_strict` formulation uses simple-path signs for one added species. The `pivot-schur_strict` formulation examines changes at every coordinate, including common residents, for adjacent bases. The `pivot-two_strict` formulation compares bases differing in one or two species. Each compares equilibria whether or not their formal coordinates are feasible.

## Coefficient products at different equilibria

Normalize the negative diagonal entries and one undirected spanning tree as in the original query. Write \(g_{ij}=|a_{ij}|>0\) for each remaining arc. Introduce a real variable \(u^S_j=x^S_j\) for every resident \(j\), and \(v^S_{ij}=g_{ij}u^S_j\) for every unnormalized arc out of \(j\). The linear outer approximation enforces the following consequences.

* The sign of \(u^S_j\) agrees with the bordered-minor numerator. The image \(v^S_{ij}\) has this same sign.
* For each fixed arc, all strict order relations between \(u^S_j\) and \(u^T_j\) agree with those between \(v^S_{ij}\) and \(v^T_{ij}\), in both directions. Ties therefore agree too.
* The equations \(r_i+\sum_j a_{ij}u^S_j=0\) for residents and the signs of this sum for absent species are imposed using the signed \(v^S_{ij}\), the unit coefficients and \(r_i\) from the empty-face polynomial.
* For an acyclic induced off-diagonal support, \(D_S=1\). Its coordinate and rate variables then equal their numerators exactly. At the full basis \(u^*_{j}=x^*_j\), and \(v^*_{ij}=g_{ij}x^*_j\) is an existing lifted variable.

These constraints are linear real arithmetic with Boolean combinations. A real matrix yields a simultaneous assignment on every basis, including the infeasible ones. Hence UNSAT proves the universal absence of a strict-gain invasion cycle. The converse is unnecessary. The `flux_strict` encoding uses these constraints and `flux-schur_strict` adds adjacent-basis Schur comparisons. [Generator](invasion_pivots.py) · [Analytic permanence criterion](WEAK-GRAPH.md)

## Certificate inventory

Of the preceding 1,986 undecided strong five-species classes, 47 have eight arcs and are certified in the separate eight-arc sweep. For the other 1,939, direct one-step path signs certify 1,346. Adjacent Schur comparisons certify 233 further cases (one after relabelling). Two-coordinate comparisons certify 151, coefficient-product order certifies 207, and coefficient-product order combined with adjacent comparisons certifies the last two. The exact submitted labellings are stored in the manifest. Z3 and cvc5 both returned UNSAT on each of the 1,939 formulas, with cvc5's `check-proofs` option enabled. The rational five- and six-species counterexamples remain SAT when their own fixed parameters are substituted in the new formulas. [Five-species manifest](invasion-pivots.tsv) · [Eight-arc additions](invasion-eight-extra.tsv) · [Solver replay](check_invasion.py)

## Normalizations in the closed-family proofs

In optional mode every off-diagonal edge, including every possible tree edge, has its own unconstrained nonnegative magnitude. For any actual realization with positive equilibrium \(x^*\), the change \(x_i=x_i^* y_i\) followed by positive row scaling gives
\[
 A'_{ij}=\frac{A_{ij}x^*_j}{-A_{ii}x^*_i},\qquad r'_i=\frac{r_i}{-A_{ii}x^*_i}.
\]
This preserves zeros, signs, equilibrium supports and the signs of all missing-species rates. It gives \(A'_{ii}=-1\) and the all-ones equilibrium. Thus lifted variables with the same gain monomial are equal for all species and the empty monomial is one. The `hybrid0qu_strict` encoding imposes these equalities. It uses no spanning-tree normalization. The fixed rational controls assign the normalized gains, all formal resident coordinates, and their actual products at each equilibrium. All four obstruction controls have a cycle in both solvers under these assignments.

Two further sound relaxations use the same face equations. In `hybrid1qv_strict`, an optional arc can be inactive; in that case all its flux variables vanish. For an active arc the full order of its input coordinates is preserved. In `hybrid1qaz_strict`, order comparisons are restricted to each coordinate's comparison with its full-face value. Additional inequalities use the expansion of \(D_S\) into the empty term 1 and products of the negatives of directed cycle gains for mutually disjoint cycles. All those terms are nonnegative, so \(D_S\ge1\). For any actual formal coordinate or rate \(u\) on \(S\), its numerator \(z=D_Su\) therefore satisfies \(z\ge u\) for \(u\ge0\) and \(z\le u\) for \(u\le0\). Within that basis multiplication by the single positive \(D_S\) preserves the order of every pair of coordinates or rates. These inequalities apply on infeasible bases as well. [Closed-family generator](invasion_hybrid.py) · [Retained families](invasion-cover.tsv)

## Retaining a guaranteed resident

Suppose the original system has a compact absorbing set and an interior equilibrium, and \(-A\) is a P-matrix. Restrict to a compact forward invariant absorbing set where an already certified collection \(U\) stays uniformly positive. Let \(R\) be its complement and
\[
 C=A_{RR}-A_{RU}A_{UU}^{-1}A_{UR}, \qquad
 s=r_R-A_{RU}A_{UU}^{-1}r_U.
\]
The restricted interior equilibrium \(x^*_R\) is strictly positive, and \(-C\) is a P-matrix by principal-minor quotients. A feasible equilibrium with all of \(U\) projects to a feasible residual equilibrium. The invasion rates of residual absentees are identical under projection. This also holds for the time means of invariant ergodic measures since every resident has mean per-capita growth zero. [Hofbauer, Kon and Saito, Lemma 4.3](https://www.cc.miyazaki-u.ac.jp/konr/pdf/Hofbauer_Kon_Saito_2008_JMB.pdf)

If the residual has an ordered certificate, each strict-invader step therefore applies on the original absorbing set. The generalized food-chain theorem supplies exactly such an order for each realization (Hofbauer–Kon–Saito, proof of Theorem 2.5). For a diagonal Lyapunov certificate let \(D>0\) be diagonal with \(DC+C^\top D<0\). At every feasible proper residual mean \(z\), put \(\lambda=s+Cz\). Since \(z_i\lambda_i=0\),
\[
 (x^*_R)^\top D\lambda=-(z-x^*_R)^\top DC(z-x^*_R)>0.
\]
These are positive average-growth weights for all boundary measures on the reduced coordinates. On the absorbing set for \(U\), the original rates and the reduced rates have the same invariant means, so the same average Lyapunov criterion applies.

For a residual weak-graph certificate, every support of the original resident slab is \(U\cup S\). Projection identifies this support with \(S\), preserving all gain and loss signs. Thus its graph embeds in the acyclic graph certified for \(C,s\). The isolation and connection proof on this slab is the relative version in the hybrid theorem. Equivalently, the adjusted coordinates
\[
 \ell_i=\log x_i-A_{iU}A_{UU}^{-1}\log x_U
\]
have \(\dot\ell_i=s_i+(Cx_R)_i\) and differ from \(\log x_i\) by bounded functions. All zero-rate and strict-gain estimates are unchanged. The same reasoning applies after an initial sequence of guaranteed residual residents. [Relative face proof](HYBRID.md) · [Zero-rate estimates](WEAK-GRAPH.md)

For an admissible strong six-species graph and a guaranteed resident \(U=\{h\}\), compress every path through \(h\) to get the sign enclosure of the five-species residual. The union of candidate arcs is strongly connected because every original path between remaining vertices compresses. The decision test requires all five-species cycles in the enclosure to have exactly one negative edge under every sign choice. In particular each candidate arc has a unique sign, since every arc of a strong graph lies on a simple cycle. Every sign-definite candidate arc is realized with strictly nonzero magnitude by the path expansion. If this five-species graph avoids the four motifs, the completed strong five-species census gives one of the transferable certificates above. The algorithm can choose the first resident differently for different intrinsic growth signs using the existing saturated-support matching argument. [Matching algorithm](Sequential.cs)

## A residual with several components

For the optional-coefficient test some Schur entries may vanish. Suppose a residual sign pattern is cycle-admissible and avoids the four five-species motifs. If it is reducible, order its strongly connected components so earlier blocks have no dependence on later ones. In each block the per-capita equations for the adjusted logarithms depend only on that block once earlier persistent species have been eliminated. Principal block triangularity leaves the diagonal block unchanged; its positive equilibrium coordinates are the restriction of the full positive equilibrium. Every proper block here has size at most four. The four-species proof and its lower-dimensional cases give an order of strictly invading species on the feasible equilibrium supports of that block. Environmental coordinates in the remaining blocks do not enter its adjusted per-capita equations. Every ergodic mean of the ambient flow whose earlier residents stay positive therefore projects to a feasible mean for this block, with identical missing-species rates. Each ordered invasion step transfers to the ambient slab by the single-species average-growth lemma. This proves persistence component by component. In particular the actual five-species residual can be tested even when the maximum template admits deletions that split its support.

The optional Schur query uses the hybrid failure criterion. If a set \(U\) of guaranteed residents has formed, every subset \(H\) of \(U\) also stays uniformly positive. A failed realization must satisfy the following conditions simultaneously.

* For \(|H|=1\), its actual five-species Schur complement either has a cycle violating admissibility or contains one of the four five-species motifs.
* For \(|H|=2\), the four-species residual must violate cycle admissibility. For \(|H|=3\), the three-species residual must contain an all-negative directed triangle.
* Four guaranteed residents leave a P-matrix pair, which always has an ordered certificate.

For each candidate \(H\) the linear expression \(-D_H C_{ij}x^*_j\) computed above gives the sign of the *actual* effective coefficient, including a zero coefficient. Testing its sign for every cycle and motif placement gives the Boolean hypotheses for the arithmetic proof. [Conditional Schur queries](invasion_schur.py)

## Simultaneous blockers

Let \(S\) be a feasible support proposed to block species \(i\) and let \(T\) be any feasible support containing \(i\). In the comparison formula at \(H=S\cap T\), the term \(-C_{ii}x^T_i\) in \(\lambda_i(S)-\lambda_i(T)\) is strictly positive. If no positive path through \(H\) goes from any other vertex of \(T\setminus S\) to \(i\), and no negative path through \(H\) goes from \(S\setminus T\) to \(i\), all the other terms are nonnegative. Hence \(\lambda_i(S)>0\), so \(S\) cannot block \(i\) when \(T\) is present.

Two distinct feasible supports \(S,T\) also have at least one strictly positive invasion among the species of \(S\setminus T\) invading \(T\) and \(T\setminus S\) invading \(S\). Indeed, apply the sign nonreversal property of \(-A\) to \(x^S-x^T\). At a common resident the growth difference vanishes, and outside the union the coordinate difference vanishes. The remaining coordinate products are \(x^S_i\lambda_i(T)\) or \(x^T_i\lambda_i(S)\), respectively. At least one is positive.

The matching test first checks Hall's condition. If it permits a matching, a further finite search assigns one feasible nonpositive blocker to each possible next resident and tests the two consequences above. Intrinsically nonpositive species with no positive resident input are included among the known nonpositive rates. The empty support, full support and positive-intrinsic-rate singleton supports are always feasible. A failed assignment only proves that the chosen candidate species cannot all be blocked at once. The recursive continuation checks the subsequent persistence proof for every candidate.
