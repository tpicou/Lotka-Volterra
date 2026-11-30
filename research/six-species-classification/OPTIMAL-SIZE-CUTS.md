# Combining optimal-mixture certificates on the same support

Three sign classes require the grouped resident-weighted moment test together with separate exclusions for particular positive-mass communities. A *support* below means a set of species at a community. A *selector set* is the set of community supports receiving positive mass. The canonical keys and the root-by-root selector sets are in the [lookup](optimal-size-cuts.tsv) and [proof manifest](optimal-size-cut-proofs.jsonl).

## Why the support exclusions transfer

Use the normalization in [An optimal saturated mixture](OPTIMAL-MIXTURES.md). In these units, the positive equilibrium is the all-ones vector and the self-interaction coefficients are all \(-1\). Let \(G^S\in\mathbb R^6\) be the growth vector at an actual community \(S\) in the component. If a saturated mixture exists, minimize \(\sum_i (Gw)_i\) over probabilities on these communities with \(Gw\le0\). This finite linear program has an optimum. Complementary slackness supplies a positive price \(p=\mathbf1+\lambda\) and a level \(\beta\) such that
\[
 p^\top G^S \ge \beta,\qquad
 p^\top G^S=\beta\quad (w_S>0),\qquad
 \lambda_i(Gw)_i=0 .
\]
The occupied growth vectors lie in an affine hyperplane of dimension five. Carathéodory's theorem gives the same mean growth using at most six of them. If two communities have the same growth vector, one representative suffices. Choose this reduced mixture and retain its price. The reduced mixture still satisfies saturation and optimality. Recompute its population means and its resident-weighted barycenters from its new weights. The six-point bound and the rescaling and pricing identities used here are in [OptimalMixtures.lean](../../Maths/SixSpeciesClassification/OptimalMixtures.lean).

Write \(y^S_j\) for the normalized population of species \(j\) at community \(S\). The fixed-support chart uses abundance \(p_j y^S_j\) and growth \(p_i G_i^S\), preserving the diagonal value \(-1\). It records shared column sums of the interaction matrix and, for specified selector sets, principal-coordinate identities. The grouped test uses abundance \(y^S_j/d_j\), where \(d_j\) is the reduced mixture's mean abundance when positive and \(1\) otherwise. The growth in this chart is also \(p_i G_i^S\). The diagonal magnitude becomes \(p_i d_i\), an independently variable positive magnitude in the grouped query. Every occupied coordinate has unit mean. The two descriptions represent the same chosen mixture and price. In particular their selector sets agree. A refutation with one chart therefore rules out exactly that selector set in the grouped test. [Fixed-support chart](optimal_charts.py) · [Grouped chart](optimal_size_biased.py) · [Resident-weighted identities](SIZE-BIASED.md)

## Finite replay

For each class the verifier regenerates the full cycle list. It refutes four raw roots with a feasibility-only query before building the compatible component around each of the 15 retained roots. For each class, 29 fixed-support cuts use column sums and six additionally use principal-coordinate identities. Seven listed selector sets have seven members and are excluded by the six-point bound. Each final grouped query imposes that bound and the disjunction excluding each listed selector set. A selector set absent from the manifest remains available subject to the common constraints. The verifier checks each listed cut and every final formula. It also requires the rational attracting-cycle example N1 to satisfy the grouped constraints and an independent diagonal control to violate them. [Verifier](check_optimal_size_cuts.py)

The full replay has 12 feasibility exclusions, 87 column cuts, 18 principal-chart cuts and 45 grouped root refutations, each independently checked by Z3 and cvc5. The 21 listed seven-member cuts are checked by counting. These are computational certificates using the analytic component and permanence implications in the paper. The finite solver results are distinct from the algebraic lemmas verified in Lean.

Compile the AnchorScopes scanner as described in the [reproduction notes](ORDERED-MIXTURES.md) and run the following command from this folder with the cvc5 Python package installed.

~~~sh
python check_optimal_size_cuts.py --scope-command mono /tmp/AnchorScopes.exe --z3 /path/to/z3 --workers 3
~~~
