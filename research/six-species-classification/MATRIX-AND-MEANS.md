# Connecting the matrix, resident means and local exclusion

These five modules connect the Profile A scalar inequalities to the literal interaction matrix, physical equilibria on each face, canonical relabelling and the means of invariant resident populations. [Invariant measures](INVARIANT-MEASURES.md) · [Profile A permanence](../../Maths/SixSpeciesClassification/ProfileAUVWPermanence.lean)

| Module | Public theorems | New formal connection |
|---|---:|---|
| [PositiveEquilibriumNormalization](../../Maths/SixSpeciesClassification/PositiveEquilibriumNormalization.lean) | 26 | Positive-equilibrium coordinates, exact interaction signs and support, actual ODE equivalence, and weighted/integrated growth transport with positive species speeds retained |
| [ResidentMeanBridge](../../Maths/SixSpeciesClassification/ResidentMeanBridge.lean) | 10 | Actual compact invariant resident populations give positive mean populations, zero absent populations and the matrix's resident equilibrium equations |
| [ProfileAMatrix](../../Maths/SixSpeciesClassification/ProfileAMatrix.lean) | 14 | Literal matrix and selected physical faces construct every required resident identity and all six saturation rows, then invoke the earlier local exclusion |
| [ProfileACanonical](../../Maths/SixSpeciesClassification/ProfileACanonical.lean) | 34 | Exact canonical key/sign binding, all 64 support-mask transports, 49 distinct local families, physical-face and growth transport, and exclusion in canonical coordinates |
| [ProfileAInvariantMeans](../../Maths/SixSpeciesClassification/ProfileAInvariantMeans.lean) | 5 | Compose actual invariant resident means with the literal matrix exclusion, including integrals of the actual per-capita rates |

The normalization keeps the factor `s_i=-B_ii*q_i>0` for each species:
`u'_i=u_i*s_i*sum_j C_ij*(u_j-1)`. The coordinate transformation is proved
in both directions at the same time parameter. No assertion about discarding
these factors is needed. The factors are common across communities and can
be cancelled after taking a weighted growth sum or a mean.

For profile A, the source alternatives are faces 7, 15 and 23, the fixed faces
are 27 and 57, and the terminal alternatives are 44, 45 and 46 in displayed
coordinates. Each alternative block has a nonnegative normalized weight triple;
physicality is required only for positive-weight alternatives. Four strictly
positive block masses multiply the source, fixed-27, terminal and fixed-57
growth vectors. Lean proves that the six resulting rows cannot all be
nonpositive. The earlier scalar resident identities are derived within this
proof from the actual matrix equations.

The invariant-mean application allows eight different compact metric
resident domains. It assumes continuous invariant flows, probability
measures, bounded continuous population coordinates, the actual resident
ODE, strict positivity of resident populations everywhere, and absent
coordinates identically zero. It proves that their means satisfy the
physical face equations and that their actual mean growth rates cannot
form the specified saturated mixture. Unselected alternatives need no
physicality or ODE assumptions.

The canonical key is `1c9530a20:140500800`. The proof binds all coefficient
signs and zeros, the species permutation, and every support mask. Seven
nonempty source choices times seven nonempty terminal choices give exactly
49 distinct local families. This is a local family count, not an exhaustive
classification or a proof that every possible boundary component is covered.

## From local inequalities to permanence

Positive-equilibrium normalization gives a positive speed in each growth row. The original-coordinate theorem identifies the normalized matrix and transports signs and weighted mean growth across those row speeds. Compact resident sets and boundary placement then allow the local exclusions to apply to the original flow. [Profile A construction and permanence theorem](../../Maths/SixSpeciesClassification/ProfileAUVWPermanence.lean)

## Verification and evidence

All five modules are imported by `Maths.lean`. The integrated verifier stages
the exact sources, freshly compiles the additions and root, kernel-replays
each addition and the full `Maths` namespace prefix, checks the complete
transitive standard-axiom audit, and runs the source guard and negative
controls. Previously checked source files are unchanged apart from the five
root imports. Reused Maths/OAI objects are reconciled to earlier recorded
hashes; OAI and third-party imports are cached dependencies, not freshly
rebuilt or individually replayed in this checkpoint. All five additions
also have independent source-level mathematical reviews.

[Supplementary proof and certificate methods](supplement/supplement.pdf)
· Integrated receipt
· Final bound report
