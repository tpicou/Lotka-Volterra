# Size-biased mixtures of boundary communities

Let a finite family of feasible boundary equilibria carry strictly positive masses $w_s$ summing to one. A necessary condition for the proposed saturated mixture is that its mean invasion rates are all nonpositive. The occupied species are those present at some active equilibrium. For each of these species, divide its abundance coordinate by its strictly positive mean. Choose any positive units for the other species. Divide each transformed growth row by the magnitude of its diagonal entry. These changes preserve all growth signs and zero constraints. Every occupied abundance $X_i$ now has $\mathbb E X_i=1$. Expectations refer to the finite law $w$.

## Constraints from second moments

For every occupied species $i$, the numbers $w_s X_i(s)$ form a probability distribution supported precisely on the active communities containing $i$. Its mean vector has coordinates

$$
 B_{ij}=\mathbb E[X_i X_j].
$$

Thus $B_{ij}=B_{ji}$, and this common value is strictly positive exactly when some community contains both species. For an affine growth function $g_h$, its value at the $i$th mean vector is the average of $g_h(X(s))$ under that distribution. In particular $g_i(B_{i\bullet})=0$. Both abundance and growth therefore straddle their size-biased mean whenever they vary among the communities containing $i$. For occupied $i,j$, the covariance is $B_{ij}-1$. The diagonal equals one precisely when the abundance is constant. Finally each real coefficient vector $v$ on occupied coordinates gives

$$
v^\top Bv\ \geq\ \biggl(\sum_i v_i\biggr)^2
$$

by nonnegativity of the variance of $\sum_i v_i X_i$.

The verifier introduces a single symmetric moment entry for each pair. It adjoins the size-biased means to the shared-order constraints on interaction inputs and enforces the identities above. For the variance test it takes every vector on two or three occupied coordinates whose nonzero entries are $+1$ or $-1$. Every true saturated mixture supplies an assignment to this rational linear-arithmetic relaxation. An unsatisfiable formula excludes the active stratum. A satisfying assignment leaves the stratum undecided. [Query generator](size_biased.py) · [Lean identities for size bias](../../Maths/SixSpeciesClassification/SizeBiased.lean)

## Scope of the calculation

The search examined all 291 signed graphs left undecided at the November 26 checkpoint. The grouped formula certified 40 graphs across 385 surviving rooted cycles. Before assembling those components, both solvers verified 71 cycle-feasibility exclusions. No timeout, unknown, or surviving assignment contributed a verdict. The 251 other graphs remained undecided by this calculation.

Two of the 40 graphs also have exhaustive proofs that treat positive-mass subsets one at a time. The public manifest retains these alternate proofs for `1ca528420:140408400` and `662928420:602008020`. They account for 7 and 86 two-solver stratum exclusions, respectively. They are included once each in the 40-class total.

## Whole-pattern replay

The verifier regenerates complete rooted boundary cycles, propagates principal-minor implications, joins compatible overlapping cycles, and considers every nonempty set of positive-mass communities in each resulting component. Each positive-mass community is feasible, so its resident-deletion growth signs are strictly positive. The established algebraic tests handle the strata on which they suffice. The remaining strata require the size-biased formula to be unsatisfiable in both Z3 and proof-checking cvc5. A root index may be omitted only when both solvers first prove its infeasibility using the existing ordered-node test without saturation assumptions. If a surviving cycle lies in a proper face, the replay rejects the claim.

The component version places a Boolean selector on every prospective community. A selector is true exactly when its mixture mass is positive. A species is occupied when some selected support contains it. Its mean is one in that case and zero otherwise. A second moment is positive exactly when both species co-occur on a selected support. The bounds on a tilted mean use only selected supports containing the tilting species. Physical equilibria are required at every root support and every selected support. At an unselected support outside the designated root the formula permits arbitrary positive values in the named face. Thus the formula also covers the possibility that such a support has no resident equilibrium. A hypothesized recurrent mixture always gives a satisfying assignment with its actual support selectors. A single unsatisfiability certificate can therefore exclude all the root's positive-mass strata at once. When a setting lists excluded strata, the verifier first proves each individually and only then removes its Boolean selection from the component query. [Component formula](joint_size_biased.py)

The eleven-interaction pattern `1ca528420:140408400` has four rooted cycles. The first root has four strata that require the new formula, including the community masks (22,41,51,60). The second root requires two such exclusions and the third requires one. The established tests already settle every stratum of the fourth root. No root removal is used in this example.

### One stratum by hand

For the active masks $22,41,51,60$ every species varies. Write $C_{ij}=\operatorname{Cov}(X_i,X_j)$ in the original abundance units and suppose every mean growth rate is nonpositive. Resident complementarity gives $\sum_j a_{ij}C_{ij}=-\mu_i \bar g_i\geq0$. Because $a_{ii}C_{ii}<0$, each row needs a strictly positive off-diagonal contribution. Row 0 has only a negative input from 5, so $C_{05}<0$. Row 5 has positive inputs from 0 and 2, hence $C_{25}>0$. The same test in rows 2, 3, 4 and 1 gives $C_{23}>0$, $C_{34}>0$, $C_{14}<0$ and finally $C_{15}>0$.

Now $C_{15}=\mathbb E[X_1(X_5-\mu_5)]>0$. Some community containing species 1 must have more than the mean abundance of species 5. Among the active communities only mask 51 contains both. Hence $x_5^{51}>\mu_5$. At 51 both species 0 and 5 are resident and species 2 is absent. Subtracting the assumed nonpositive mean growth in row 5 from its zero growth at 51 yields
$$
 a_{50}(x_0^{51}-\mu_0)\ \geq\ |a_{55}|(x_5^{51}-\mu_5)+a_{52}\mu_2\ >\ 0.
$$
This puts both 0 and 5 above their means at 51. The growth of species 0 strictly decreases in both coordinates and depends on no others, so its growth at 51 is strictly below its nonpositive mean growth. This contradicts residency. The Lean lemmas `worked_covariance` and `worked_resident_contradiction` verify the covariance sign chain and this last row contradiction. [Worked Lean proof](../../Maths/SixSpeciesClassification/SizeBiased.lean)

The positive control uses a diagonal self-limited system. The negative control preserves the known saturated return in the attracting N1 example, even after the five protected endpoint rows are required to have zero average. The real-valued moment identities are formalized in Lean. The cycle enumeration and two-solver verdicts remain separate finite computations. [Verifier](check_size_biased.py) · [Canonical classes](size-biased.tsv) · [Proof settings](size-biased-proofs.tsv)

Compile the three AnchorScopes C# source files as in the other rooted-cycle checks. With the cvc5 Python package, a Z3 executable and that enumerator, run the following from the repository root.

~~~sh
python -B research/six-species-classification/check_size_biased.py --workers 2 --z3 /path/to/z3 --scope-command mono /path/to/AnchorScopes.exe
~~~

Add `--group-all` to use the grouped formulation at all 385 rooted cycles, including the two patterns with alternate fixed-stratum proofs. The default replays the mixed manifest.

## Protected endpoint rows

For an edge from community $s$ to community $t$ in a recurrent return, the endpoint argument gives an occupation measure with nonpositive mean growth in all rows and zero mean growth for every species in $s\cup t$. Adding these equalities to the grouped size-biased formula can rule out that edge. To close a rooted support list the verifier removes the edges whose formulas are unsatisfiable and checks that the remaining edges contain no directed cycle visiting all listed supports exactly once. The occupation measures used for different edges may differ. [Paper, “Using zero mean growth on a return edge”](supplement/supplement.typ) · [Endpoint verifier](check_size_biased_endpoints.py)

This extension screened the 251 graphs left undecided by the ordinary grouped calculation and certified two. Each graph has four surviving root lists, with one protected union mask per root sufficient to rule out every spanning order. In scanner order the masks are $47,47,47,59$ for `5cc4b0220:548010200` and $47,55,47,47$ for `6e950a120:648100100`. Both solvers checked all eight formulas. In a control using the N1 return, both solvers permit strictly negative mean growth for species 1 when the other five species are protected. Requiring zero mean growth in all six rows makes the same control unsatisfiable. [Canonical classes](size-biased-endpoints.tsv) · [Root settings](size-biased-endpoint-proofs.tsv)

~~~sh
python -B research/six-species-classification/check_size_biased_endpoints.py --workers 2 --z3 /path/to/z3 --scope-command mono /path/to/AnchorScopes.exe
~~~
