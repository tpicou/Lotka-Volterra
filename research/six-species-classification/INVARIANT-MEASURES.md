# From invariant probabilities to physical community means

The six modules below decompose an invariant probability by exact population support. They derive the mean densities and growth rates of the occupied communities without assuming a common positive lower bound on their residents. The original-coefficient Profile A proof uses this decomposition to exclude saturated boundary measures. [Profile A proof](../../Maths/SixSpeciesClassification/ProfileAUVWPermanence.lean)

| Module | Public theorems | New formal connection |
|---|---:|---|
| [ResidentMeanAE](../../Maths/SixSpeciesClassification/ResidentMeanAE.lean) | 7 | Smooth logarithmic regularization proves zero resident mean growth under almost-everywhere positivity, then supplies physical mean equations with positive species speeds retained |
| [InvariantSupportPartition](../../Maths/SixSpeciesClassification/InvariantSupportPartition.lean) | 16 | Normalized restrictions to finite invariant measurable cells remain invariant probabilities when their mass is positive; the measure and its integrals reconstruct with the original cell masses |
| [PopulationSupport](../../Maths/SixSpeciesClassification/PopulationSupport.lean) | 11 | The actual population ODE preserves each exact support on the stated finite time interval, giving the exact preimage equality required for conditioning |
| [ProfileARealization](../../Maths/SixSpeciesClassification/ProfileARealization.lean) | 17 | Extract positive parameters from every compatible normalized matrix, normalize arbitrary original realizations, and prove the local physical-mixture exclusion for their actual growth rows |
| [InvariantPhysicalMeans](../../Maths/SixSpeciesClassification/InvariantPhysicalMeans.lean) | 9 | Compose support invariance, conditioning and almost-everywhere resident means into finite physical mean equilibria that reconstruct every actual affine growth integral |
| [ProfileAActualMeans](../../Maths/SixSpeciesClassification/ProfileAActualMeans.lean) | 5 | Exclude the specified mixtures of actual invariant mean growth rates for every original realization of the profile A key admitting a positive equilibrium |

## The resident-mean extension

The proof uses `log(v+epsilon)` for `epsilon>0`. Its derivative along the
population ODE is `v/(v+epsilon)` times the actual per-capita growth rate.
Invariance makes the mean of this derivative zero. The multiplier lies
between zero and one and tends to one wherever `v>0`; dominated convergence
therefore proves zero resident mean growth when `v>0` almost everywhere.
The proof needs neither an integrable `log(v)` nor a positive lower bound
for `v` on the measure's topological support.

The ambient assumptions remain explicit: a compact metric Borel domain,
a jointly continuous invariant flow, nonnegative continuous populations,
and the actual population ODE. The domain may contain smaller faces.
Positive species speeds remain in the ODE and are cancelled only after
integration when zero or nonpositive rates are transported.

## Finite support decomposition

The scalar ODE gives a positive exponential multiplier for each population
coordinate over the unit interval used by these theorems. Both zero and
positive coordinates are therefore preserved. The exact-support cells are measurable, disjoint
and exhaustive, and have exact preimage invariance under the flow.

Conditioning on a positive-mass cell gives an invariant probability on the
**same compact ambient domain**. The cell itself need not be compact.
Its resident coordinates are positive almost everywhere and its absent
coordinates vanish almost everywhere, so its mean is a physical face
equilibrium. Zero-mass cells need no physicality assumptions. Their weights
are zero. The construction uses no ergodic decomposition.

For six species there are 64 support cells. If the original probability
is concentrated on the boundary, the full-support cell has weight zero.
The empty-support cell is retained when it has positive mass.

The original measure is reconstructed from its conditional measures. The
physical mean equilibria reproduce its **affine growth integrals**; the
theorem does not identify the original distribution with point masses at
those equilibria. Nonlinear observables are not asserted to be preserved.

## Original profile A realizations

For canonical key `1c9530a20:140500800`, Lean now handles an arbitrary original
matrix with the exact required signs, including all zero entries. Negative
diagonal magnitudes are unrestricted. Given a positive equilibrium, the
proved normalization gives diagonal entries minus one, after which Lean
extracts the twelve positive parameters and reconstructs the canonical matrix.
The proof retains the positive species speeds. The physical face mixture
theorem then applies to the original coefficients and intrinsic growth vector.

The final mean-rate theorem uses the canonical source faces 49, 57 and 51,
fixed faces 43 and 46, and terminal faces 28, 60 and 29. Nonnegative normalized
source/terminal weights represent all 49 nonempty alternative selections.
Only positive-weight alternatives need the invariant face assumptions.
The eight probabilities may live on different compact domains. Four positive
block masses cannot give nonpositive actual mean growth in all six rows.

## Application to Profile A

The support decomposition applies to a compact invariant population system. To obtain permanence one must identify which occupied supports can recur together. The Profile A theorem constructs the compact dynamics and establishes this placement for the base class and the seven optional relatives. [Base class](../../Maths/SixSpeciesClassification/ProfileAUVWPermanence.lean) · [Family theorem](PROFILE-A-UVW.md)

## Verification

All six modules are imported by `Maths.lean`. Verification freshly compiles
the additions and root, replays each addition and the complete `Maths`
namespace prefix in the kernel, runs the transitive standard-axiom audit,
and checks the source guard and axiom-audit negative controls. Every addition has
an independent mathematical review. Earlier source and cached project-object
hashes are checked; OAI and third-party imports remain cached dependencies.

[Supplementary proof and certificate methods](supplement/supplement.pdf)
· Integrated receipt
· Final bound report
