# Small blocks and a separate numerical sweep

This note reviews the earlier block proof and census tiers at [`f799b72`](verification/README.md). The [general theorem](../../Maths/SixSpeciesClassification/Hybrid/FinalAssembly.lean) covers all component sizes. The numerical sweep below asks a different question about the applicability of one sufficient test.

For negative diagonal entries, `classification_of_two_species_blocks` proves both implications of the six-species classification for any topologically ordered partition into blocks of at most two vertices. A topological ordering of the strongly connected components gives such a partition whenever each component has size at most two. The theorem accepts the ordering as an input. Its proof covers every real realization with the specified signs and every growth vector admitting a positive equilibrium. [Equivalence](../../Maths/SixSpeciesClassification/TwoSpeciesBlocks.lean)

| Largest strongly connected component | Six-species classes with positive certificates | Share of 72,420,703 |
| --- | ---: | ---: |
| 1 or 2 | 26,718,183 | 36.89% |
| 3 or 4 | 39,354,259 | 54.34% |
| 5 | 5,356,643 | 7.40% |
| 6 | 991,618 | 1.37% |

These are external census counts. To reproduce them, filter the TSV to `n = 6` and `certificate_mask = 8`, group by `largest_scc` and sum `unlabelled`. The counts at sizes one through four are 5,047,110, 21,671,073, 24,777,439 and 14,576,820. The graph reason that the first two groups contain no listed obstruction is that every listed obstruction is **strongly connected** and has at least five vertices. Its image must lie in a single strongly connected component of the host. [Census](census.tsv) · [Connectivity of the printed rows](../../Maths/SixSpeciesClassification/CatalogueConnectivity.lean)

## What happens to a same-sign reciprocal pair

Both `++` and `−−` give a strictly positive reciprocal product. The proof constructs a matrix of the prescribed signs with a nonzero kernel vector. For one fixed growth vector, the resulting affine family of equilibria contains positive equilibria arbitrarily close to a coordinate hyperplane. Their constant trajectories violate any proposed common eventual lower bound. The construction allows further interactions in the host. The public corollary `reciprocal_failure_realization` states explicitly that a sign-compatible matrix and growth vector exist, with a positive equilibrium and failure of the common ecological permanence predicate. On the positive side the block proof constructs invasion weights and applies the component-transfer theorem. [Matrix and equilibrium construction](../../Maths/SixSpeciesClassification/NecessaryFeedback.lean) · [Existential witness](../../Maths/SixSpeciesClassification/ReciprocalFailure.lean) · [Block proof](../../Maths/SixSpeciesClassification/TwoSpeciesBlocks.lean)

## Ordered invasion and the 3–4 species tier

The dynamical implication `admissible_permanent_of_ordered_invasion` is proved. `common_permanence_of_ordered_invasion` combines it with the existing global positive flow theorem. For a fixed admissible realization, its hypothesis is an ordering of the six species for which the first absent species has strictly positive per-capita growth at every feasible proper resident equilibrium. The order may depend on the coefficients and growth vector. Using this particular test for a whole sign class would require an order for each realization, including boundary input from other components. Size three or four alone does not supply this ordering. Other sufficient tests, including component-specific weights, can cover cases without that order. [Dynamical implication](../../Maths/SixSpeciesClassification/OrderedInvasion.lean) · [Ecological conclusion](../../Maths/SixSpeciesClassification/InvasionOrderWeights.lean) · [Component transfer](../../Maths/SixSpeciesClassification/ComponentInvasion.lean)

## What an exact Jansen failure can establish

For a fixed finite table of actual proper boundary equilibria, an ordered-invasion certificate implies a single strictly positive weight vector with positive weighted growth at every row. Give the ordered species weights `1, t, t², t³, t⁴, t⁵`. In each row, all terms before the first absent species vanish and that species has positive growth. Its term therefore dominates for all sufficiently small positive `t`. Finiteness gives one `t` that works for all rows. Lean proves this implication in `common_weights_for_ordered_equilibria`. [Finite weights and proof](../../Maths/SixSpeciesClassification/InvasionOrderWeights.lean)

An exact infeasibility certificate for those same rows rules out a global invasion order for that realization. One sufficient certificate is a nonnegative mixture of actual boundary growth rows whose coefficients sum to one and whose mixed growth is nonpositive in every coordinate. Its inner product with any proposed positive weighting is nonpositive, whereas weighting each row first would yield a strictly positive mixture. To check a reported numerical failure, supply the exact coefficients of the realization, the growth vector and a positive equilibrium, the boundary supports and their equilibrium coordinates, and the dual coefficients or an equivalent exact infeasibility proof.

A solver tolerance, a near-zero margin and recovery in a finite set of simulations do not establish this certificate or decide qualitative permanence of the sign pattern. The reported sweep of 680,000 realizations, including its 18 borderline and five clear candidates, is awaiting the underlying inputs for independent replay. Several realizations can share one sign pattern. The sweep counts alone do not establish the number of distinct affected classes.

See the [proof map](verification-review.md) for the classification and [obstruction ledger](obstruction-status.tsv) for all 49 catalogue entries.
