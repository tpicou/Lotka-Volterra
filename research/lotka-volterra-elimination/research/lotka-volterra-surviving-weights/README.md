# Which persistence weights survive species elimination?

Given rational Lotka–Volterra coefficients and a set of target species, the test decides each single-species Schur deletion at original speed. A common weighting is positive on the targets, zero elsewhere and has strictly positive weighted per-capita growth at every nonnegative equilibrium missing a target. Both the source weighting and its restriction to the retained species must pass this test in their respective models. [Fifth paper (PDF)](paper.pdf) · [Editable Typst source](paper.typ) · [Lean theorem](../../Maths/LotkaVolterraSurvivingWeights/SchurWeightSynthesis.lean)

| Search result | Meaning |
| --- | --- |
| `found q` | The rational vector `q` works in the source and its restriction works after deletion. |
| `impossible` | The pivot is nonzero and no real common weighting exists, including irrational weights. |
| `zeroPivot` | The candidate has zero diagonal coefficient, so its scalar Schur substitution is undefined. |

The search covers whole equilibrium families, including singular and unbounded supports. For a nonempty retained target set, take global nonnegative trajectories starting positive on those targets. A common eventual upper bound on every coordinate gives one eventual positive lower bound on the targets. Infeasibility rules out this shared certificate. Other persistence mechanisms and the hypotheses for an attracting cycle are separate dynamical questions. [Equilibrium inequalities](../../Maths/LotkaVolterraSurvivingWeights/BoundaryWeightSearch.lean) · [Rational witness or real infeasibility](../../Maths/LotkaVolterraSurvivingWeights/RationalWeightSolver.lean)

## Jansen when nothing is deleted

The empty block leaves the coefficients unchanged. With all species targeted, only the original boundary inequalities remain. For rational coefficients, `Model.original` decides whether positive weights satisfying those inequalities exist. With globally defined nonnegative orbits and a uniform ultimate upper bound, success gives one compact subset of the positive orthant that eventually contains every positive orbit. The real-coefficient permanence theorem also accepts nonnegative weights under these hypotheses. [Empty-block identities](../../Maths/LotkaVolterraSurvivingWeights/SchurWeights.lean) · [Formalized permanence theorem](../../Maths/LotkaVolterraSurvivingWeights/JansenPermanence.lean) · [Jansen (1987)](https://doi.org/10.1007/BF00277165)

## Catalogue example

On the first connecting face of model **2088412**, the original species order is **1, 2, 4, 6, 3**. The first four are the targets. The stored catalogue weights pass on both sides of the species 1 deletion. Perturbing the weight on species 2 gives another valid source certificate whose restriction fails at the reduced origin. With the integer scaling used in Lean, its score there is **−2,390**. Starting with just the face coefficients and targets, the search gives **(1, 1, 1, 2, 0)**. Its restriction scores **33,745** at the same origin and passes at every relevant reduced equilibrium. The same source weights work for each of the five deletions considered separately on this face. For deletion of species 1, `rescue_persistence` constructs a box flow and proves an eventual lower bound from the computed weights. It uses only the inward cap inequalities from the reduced data. [Source matrix and species order](../../Maths/LotkaVolterraRelayReduction/Catalogue/Sample2088412.lean) · [Perturbation](../../Maths/LotkaVolterraSurvivingWeights/CatalogueWeightCounterexample.lean) · [Verified examples](../../Maths/LotkaVolterraSurvivingWeights/SchurSynthesisExamples.lean)

The replay also tests a three-species system with target $v$. Eliminating $z$ leaves target growth $1-u$ on the boundary equilibrium line $v=0$, $u\geq 0$. The algorithm returns `impossible`. At $u=1$ every admissible weight has zero score. Lean also checks a zero pivot and a feasible inequality system whose solution requires the search beyond its small-integer trial vectors.

## From each statement to its proof

The [reader file](ReadFive.lean) identifies the printed coefficient matrix, target order, vectors and singular example. It reports the axioms of 14 results.

| Paper | Lean entry point |
| --- | --- |
| Theorem 1 | [SchurWeightSynthesis](../../Maths/LotkaVolterraSurvivingWeights/SchurWeightSynthesis.lean) proves `zeroPivot_iff`, `impossible_iff`, `found_iff` and `found_sound`. The rational search is for a single pivot at a time. |
| Theorem 2 | [SchurWeights](../../Maths/LotkaVolterraSurvivingWeights/SchurWeights.lean) proves `survives_iff_negative` for a fixed real weighting and an invertible eliminated block. |
| Theorem 3 | [SchurWeightLP](../../Maths/LotkaVolterraSurvivingWeights/SchurWeightLP.lean) proves `survives_iff_LP_infeasible`. These are feasibility conditions for given weights. |
| Theorem 4 | [JansenPermanence](../../Maths/LotkaVolterraSurvivingWeights/JansenPermanence.lean) supplies `bounded_tails`. The search result is used in `found_persistence`. |
| Proposition 5 | [SchurSynthesisExamples](../../Maths/LotkaVolterraSurvivingWeights/SchurSynthesisExamples.lean) proves `printed_scores`, `all_five_searches`, `printed_reduction` and `rescue_persistence`. |
| Corollary 6 | [PermanenceContract](../../Maths/LotkaVolterraSurvivingWeights/PermanenceContract.lean) proves `jansen_common`. The executable conclusion is `original_common` in SchurSynthesisExamples. Both require the stated existence and boundedness assumptions. |

## Replay

The [verification record](../../verification/elimination/) contains the clean build, [reader transcript](../../verification/elimination/paper-5/statements.txt), [kernel replay](../../verification/elimination/paper-5/kernel.txt) and [example output](../../verification/elimination/paper-5/examples.txt).

Start in a fresh checkout containing only this paper’s build products. Install Elan and Python 3.10 or later. The repository pins Lean and mathlib. Run these commands in the standalone project at `research/lotka-volterra-elimination`. The package treats compiler warnings as errors. The large classification archives are unnecessary.

~~~sh
lake exe cache get
lake --wfail build Maths.LotkaVolterraSurvivingWeights
lake env lean -DwarningAsError=true research/lotka-volterra-surviving-weights/replay.lean
lake env python scripts/check_elimination.py 5
~~~

The [audit](../../Maths/LotkaVolterraSurvivingWeights/Audit.lean) includes the shared permanence modules, private proofs and all project imports of the entry point. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. The [replay script](../../scripts/check_elimination.py) compares the audit’s import closure with the target, checks the reader, and requires exactly 71 distinct project module reports from Lean’s kernel. A checkout containing other compiled project modules will fail that exact comparison.

The [executable examples](replay.lean) print these verdicts.

~~~text
2088412, first connecting face, delete species 1: [1, 1, 1, 2, 0]
2088412, first connecting face, delete species 2: [1, 1, 1, 2, 0]
2088412, first connecting face, delete species 4: [1, 1, 1, 2, 0]
2088412, first connecting face, delete species 6: [1, 1, 1, 2, 0]
2088412, first connecting face, delete species 3: [1, 1, 1, 2, 0]
Singular-support control: no common weights
~~~

To test another model, give `BoundaryWeightSearch.Model n` its rational matrix `A` and intrinsic rate vector `r`. Call `searchAll` with a finite set of target indices, or `search` with the targets and a single pivot. Lean uses zero-based indices. The catalogue replay translates those indices back to the published species labels. To rebuild the manuscript, run `typst compile paper.typ` in this folder.
