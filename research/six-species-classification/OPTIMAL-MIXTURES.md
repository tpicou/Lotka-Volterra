# An optimal saturated mixture

Let \(C\) be a finite set of actual boundary communities within a recurrent component. For each \(S\in C\) let \(G^S\in\mathbb R^6\) be its invasion-rate column. Suppose some probability vector \(w\) on \(C\) has \(Gw\le0\), coordinate by coordinate. The following reduction constrains one specially chosen mixture. It applies simultaneously to every realized root and positive-mass community in that component.

Begin by scaling each coordinate by its strictly positive interior equilibrium abundance and each row by the positive product of this abundance with the magnitude of its diagonal entry. More explicitly, if \(z\) is the positive equilibrium of the original matrix \(A\), set \(x'_i=x_i/z_i\), \(a'_{ij}=a_{ij}z_j/(|a_{ii}|z_i)\), and \(r'_i=r_i/(|a_{ii}|z_i)\). The transformed positive equilibrium is the all-ones vector and the diagonal is \(-1\). Resident zeros and all strict and weak invasion signs are preserved by these positive scalings. The weights witnessing saturation are unchanged.

Minimize \(\mathbf 1^\top Gw\) over \(w\ge0,\ \mathbf 1^\top w=1,\ Gw\le0\) in these normalized units. Its feasible set is nonempty and compact. Finite-dimensional linear-programming duality supplies \(\lambda\ge0\) and a scalar \(\beta\). With \(p=\mathbf 1+\lambda\), complementary slackness gives
\[
p^\top G^T\ge\beta \quad (T\in C),\qquad p^\top G^S=\beta \quad (w_S>0),
\qquad \lambda_i (Gw)_i=0.
\]
Indeed the Lagrangian is \(p^\top Gw+\beta(1-\mathbf 1^\top w)\); boundedness below for \(w\ge0\) gives the first inequality, and equality of primal and dual objectives gives both complementarity conditions.

The positive-mass growth columns lie on the affine hyperplane \(p^\top y=\beta\). Its dimension is five because \(p_i\ge1\). Carathéodory's theorem on this hyperplane writes the same mean growth using at most six of those columns with strictly positive weights. A choice of root continues to designate realized communities in \(C\) even if some of them receive zero weight after this reduction.

The second change of coordinates and rows is given by \(x''_i=p_i x'_i\), \(a''_{ij}=p_i a'_{ij}/p_j\), \(r''_i=p_i r'_i\). The diagonal remains \(-1\) and each growth rate becomes \(p_i G_i^S\). The sum of the six growth coordinates is therefore the same at the active nodes and at the mean, and it is at least this value at every realized root community. The new positive equilibrium has \(x_i^{*}=p_i\ge1\). Negative mean growth of species \(i\) forces \(p_i=1\).

These conclusions are linear in the variables of the common-order query. For each candidate root, the checker enumerates every subset of at most six supports in its compatible component envelope. Each selected active community and each designated root community is treated as a genuine equilibrium. Inequalities for the supporting hyperplane are imposed only on those communities. A hypothetical actual saturated mixture would produce at least one feasible query in this enumeration. If every candidate fails, the component has no saturated mixture.

Lean verifies the price-gap identity, the complementary-slackness implication, the growth rescaling, and the supporting-subset bound on any nonzero price hyperplane. The existence of optimal multipliers uses finite linear-programming strong duality. [Lean proofs](../../Maths/SixSpeciesClassification/OptimalMixtures.lean)

The checker reconstructs the canonical roots, verifies every listed root exclusion, and submits each remaining query to both Z3 and cvc5, with proof checking enabled in cvc5. The checker compares every predicted pivot sign with the exact N1 determinant ratio in all 64 bases. The attracting rational example N1 must also admit the optimal-mixture constraints. A diagonal matrix of independent species must exclude the putative mixture. The two tables must list identical keys. [Canonical classes](optimal-mixtures.tsv) · [Proof settings](optimal-mixture-proofs.tsv) · [Query generator](optimal_mixtures.py) · [Whole-class checker](check_optimal_mixtures.py)

## Shared column sums and principal coordinates

The eleven-interaction class with support mask `762908420` and negative mask `700100420` requires a combination of tests on individual active supports. Two-solver feasibility refutations exclude raw roots 0 and 1. All 15 surviving roots pass. Exactly 221 active strata use ordinary resident-weighted means, 28 use the basic pricing test, 29 use the column identities below and six additionally use principal coordinates. The [stratum settings](optimal-mixture-strata.tsv) store the last 63 choices and the hashes of the corresponding SMT formulas.

The 12-interaction class with masks `7618a2210` and `641020200` also passes this mixed test. The verifier excludes raw roots 0, 11 by infeasibility and checks the other 15. The 284 active-stratum refutations use resident-weighted means (221), basic pricing (28), column identities (29), and principal coordinates (6).

The 12-interaction class with masks `6e2928420` and `682008020` also passes this mixed test. The verifier excludes raw roots 5, 6 by infeasibility and checks the other 15. The 309 active-stratum refutations use resident-weighted means (246), basic pricing (28), column identities (29), and principal coordinates (6).

For a donor \(j\) and subset \(B\) of its receiving rows, form \(u_{Bj}^S=\sum_{i\in B} a_{ij} x_j^S\) in the price-rescaled system. The same number \(c_{Bj}=\sum_{i\in B}a_{ij}\) multiplies every sampled abundance in this expression. Its sign is the sign of \(u_{Bj}^*\) because \(x_j^*>0\). Its values therefore preserve or reverse the order of the donor abundances according to that sign. A zero coefficient makes every value zero.

For a set \(H\) of coordinate indices, start from \(\Delta g=A\Delta x\), with \(\Delta x=x^S-x^*\) and \(\Delta g=g^S\). For each \(j\), use \(g_j^S\) as the source coordinate if \(j\in H\), and \(\Delta x_j\) otherwise. Their common matrix \(Q\) consists, in species order, of the corresponding rows of \(A\) and of the identity. Its determinant is the principal minor of \(A\) indexed by \(H\) and is nonzero by admissibility. If \(v\) is a complementary row, its \(j\)-th coefficient in this basis is \(\det(Q_{j\leftarrow v})/\det Q\). A Laplace expansion bounds its possible signs. One shared multiplier then relates this input to its image at every node, including the barycenter. The resulting row sum recovers the complementary growth or displacement. The checker uses the full basis and the bases indexed by the root and active communities. The two additional Lean lemmas prove the column difference identity and the denominator-cleared row-replacement identity. [Signed-minor computation](comparison_growth.py) · [Chart generator](optimal_charts.py) · [Lean proofs](../../Maths/SixSpeciesClassification/OptimalMixtures.lean)

Run the following from the research folder after compiling the AnchorScopes scanner described in the [common-order reproduction notes](ORDERED-MIXTURES.md).

~~~sh
python check_optimal_mixtures.py --z3 /path/to/z3 --scope-command mono /tmp/AnchorScopes.exe --workers 3
python check_optimal_mixtures.py --case 762908420:700100420 --z3 /path/to/z3 --scope-command mono /tmp/AnchorScopes.exe
~~~

## A complete three-coefficient sign family

Consider the sign matrix below. Rows receive effects from columns. Each displayed strict sign allows every coefficient magnitude of that sign. Write \(a=a_{21}\), \(b=a_{62}\) and \(c=a_{51}\).

\[
\begin{pmatrix}
- &0&0&0&0&+\\
a &-&0&0&+&0\\
0 &0&-&-&0&-\\
0 &0&+&-&0&-\\
c &-&0&0&-&-\\
- &b&0&+&+&-
\end{pmatrix}.
\]

**Theorem.** Among these 27 sign assignments, the six qualitatively permanent classes are exactly those satisfying
\[
a\ge 0,\qquad b\ge 0,\qquad ab=0,\qquad c\le 0.
\]
For each of the six, every realization with an interior equilibrium is permanent. Each of the other 21 sign classes fails to guarantee permanence across its realizations. At \(c=0\) the theorem classifies all nine assignments to \(a,b\). Either positive arc alone preserves the guarantee. Adding both produces a directed cycle of purely positive interactions.

The first six rows of the proof are the following exact lookups. In particular, the permutation sending labels \(1,2,3,4,5,6\) to \(3,2,1,5,4,6\) identifies the \(+,0,0\) extension of the eleven-arc pattern with its twelve-arc representative. The verifier reconstructs and canonicalizes each sign matrix. [Optimal-mixture proof table](optimal-mixture-proofs.tsv) · [Grouped support-cut proof table](optimal-size-cuts.tsv)

| \(\operatorname{sgn}a\) | \(\operatorname{sgn}b\) | \(\operatorname{sgn}c\) | Support mask | Negative mask | Permanence certificate |
|---|---|---|---|---|---|
| 0 | 0 | 0 | `762908420` | `700100420` | Optimal mixture |
| + | 0 | 0 | `7618a2210` | `641020200` | Optimal mixture |
| 0 | + | 0 | `6e2928420` | `682008020` | Optimal mixture |
| 0 | 0 | − | `7a18b0210` | `6800b0010` | Optimal mixture with support cuts |
| 0 | + | − | `6e4870c08` | `640050c00` | Optimal mixture with support cuts |
| + | 0 | − | `76a8a1204` | `368001200` | Optimal mixture with support cuts |

Every other assignment satisfies at least one condition in the next table. Each listed simple cycle violates the necessary condition of exactly one inhibitory edge. Each witness uses only signs fixed by its condition. [Hofbauer, Kon and Saito](https://doi.org/10.1007/s00285-008-0192-0)

| Condition | Directed cycle | Signs encountered |
|---|---|---|
| \(a<0\) | \(1\to2\to5\to6\to1\) | `--++` |
| \(b<0\) | \(2\to6\to5\to2\) | `--+` |
| \(c>0\) | \(1\to5\to6\to1\) | `+++` |
| \(a>0,\ b>0\) | \(1\to2\to6\to1\) | `+++` |

The Lean calculation checks the cycle condition for all 27 assignments. Its soundness theorem covers an arbitrary list of successive distinct vertices by checking that no further unused successor exists at the recursion limit. The positive conclusions use the analytic permanence criterion and the independently replayed solver certificates listed above. The following commands print one signed cycle or one canonical positive representative for each sign assignment. [Lean proof](../../Maths/SixSpeciesClassification/OptionalArcs.lean) · [Signed-family verifier](check_optimal_family.py)

~~~sh
python check_optimal_family.py --dimensions 2 --show
python check_optimal_family.py --dimensions 3 --show
~~~

## Resident-weighted means at an optimizing mixture

Fix the actual communities in the recurrent component and choose a probability vector $w$ minimizing $\sum_i (Gw)_i$ subject to $Gw\leq0$. The exposing-price argument above supplies $p_i>0$ and $\beta\leq0$. Every actual community satisfies $p^\top G^S\geq\beta$, with equality at each positive-mass community. This step takes place before normalizing the population means.

For species $j$, let $d_j$ be its positive mean abundance on this mixture when it is occupied, and set $d_j=1$ when it is absent throughout. Write $y_j=x_j/d_j$. The occupied coordinates have unit mean. Multiplying growth row $i$ by $p_i$ gives intrinsic rate $p_i r_i$ and interaction entry $p_i A_{ij}d_j$. At every physical point and every resident-weighted barycenter the resulting growth is $p_i g_i(x)$. Its sum over $i$ is the exposing score. The self-interaction in these units has magnitude $p_i |A_{ii}|d_i$, which the verifier allows to vary. A single magnitude still multiplies every observation of coordinate $j$ in row $i$. The existing Lean identity `scaled_growth` gives this change of units by taking its coordinate multiplier to be $1/d_j$ and its growth multiplier to be $p_i$. [Lean change of units](../../Maths/SixSpeciesClassification/OptimalMixtures.lean) · [Resident-weighted mean identities](SIZE-BIASED.md)

The Boolean selectors range over every nonempty positive-mass subset of the component containing the designated root. The formula imposes the exposing lower bound at every root community and equality at each selected community. It requires none of the other candidate communities to realize the root's signs. Four roots of `6a4870c08:600050c00` have eight possible communities each, and five roots have seven each. This gives $4(2^8-1)+5(2^7-1)=1655$ possible choices across nine roots. Both solvers exclude each root with a single grouped formula. The replay also requires the N1 attracting-cycle control to admit an optimizing mixture and the independent diagonal control to exclude one. [Combined formula](optimal_size_biased.py) · [Verifier](check_optimal_size_biased.py) · [Canonical lookup](optimal-size-biased.tsv)

~~~sh
python check_optimal_size_biased.py --z3 /path/to/z3 --scope-command mono /tmp/AnchorScopes.exe --workers 2
~~~
