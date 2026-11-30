# Finite invariant support partition

`Maths/SixSpeciesClassification/InvariantSupportPartition.lean` proves the measure
decomposition step on the original ambient measurable space. No topology,
compactness, ergodicity, countable ergodic decomposition, or time-one
ergodicity is assumed.

The supplied `Partition X ι` consists of measurable cells, pairwise
disjointness, and an exact cover of `X`. The reconstruction theorems require
`Fintype ι`. For a finite measure `μ`, the component indexed by `k` is

```
component μ P k = (μ (P.cell k))⁻¹ • μ.restrict (P.cell k).
```

This remains a measure on `X`, rather than on the possibly noncompact cell.
Positive mass gives `IsProbabilityMeasure`; `cellProbability` packages that
same measure as `ProbabilityMeasure X`. Every component is concentrated in
its cell almost everywhere, and any property holding throughout the cell
therefore holds almost everywhere for the component.

For a measurable measure-preserving map `F`, the explicit hypothesis
`F ⁻¹' P.cell k = P.cell k` implies that `F` preserves the component.
Applying this pointwise in a time parameter provides all-time invariance.
Forward inclusion alone is deliberately insufficient. The argument uses
the mathlib theorem for measure preservation on restricted preimages,
then multiplies both measures by the same inverse mass.

Zero-mass cells have zero restricted measure and zero component. The
weighted measure identity

```
∑ k, μ (P.cell k) • component μ P k = μ
```

therefore includes all cells safely. For every real integrable observable,
the original integral equals the finite sum of component integrals weighted
by the real cell masses. Those masses are nonnegative, are strictly positive
exactly when the corresponding extended-real mass is positive, and sum to1
when `μ` is a probability measure. Integrability transfers to each component.

The module does not construct support cells from population coordinates,
prove their invariance from the differential equation, prove resident mean
growth vanishing, select scanner support families, or prove permanence.
Those are separate composable results. Its hypotheses describe a finite
measurable partition, not an ergodic decomposition.

Verification: the checkpoint's `check_module.py` freshly compiles this module
and runs the Lean kernel checker on it, using read-only authenticated prior
dependency objects. The result is recorded in
`../development/InvariantSupportPartition/verification.json`. The final
integrated source/axiom audit belongs to the parent checkpoint workflow.
