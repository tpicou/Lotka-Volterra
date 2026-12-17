# Local growth inequalities in Lean

This note records an earlier verification of local growth inequalities. The [general proof map](verification-review.md) covers both implications of the classification. The [680-key theorem](../../Maths/SixSpeciesClassification/Hybrid/Combined680.lean) gives all cohort verdicts.

Seven modules supply 67 public theorems for these local exclusions. They derive rate signs and strict comparisons from the resident equations. The matrix normalization, support means and boundary dynamics are developed in the companion proofs. [Matrix and means](MATRIX-AND-MEANS.md) · [Invariant probabilities](INVARIANT-MEASURES.md) · [End-to-end Profile A theorem](../../Maths/SixSpeciesClassification/ProfileAUVWPermanence.lean)

The main improvement is logical composition: important rate signs and
strict comparisons are derived from explicit resident equations and weak
saturation rows. They are not merely supplied as final inequalities to a
generic contradiction lemma. Optional zero coefficients and zero-weight
support alternatives are included where the theorem statements permit them.

| Module | Public theorems | What Lean now proves |
|---|---:|---|
| [AveragedPopulationExclusion](../../Maths/SixSpeciesClassification/AveragedPopulationExclusion.lean) | 12 | The complete conditional resident-data exclusion: all eight rate signs, both compensated pair products and contradiction of four positive weighted rows |
| [ProfileAExclusion](../../Maths/SixSpeciesClassification/ProfileAExclusion.lean) | 9 | Physical source separation, all eight rate signs, four strict comparisons and the complete conditional local exclusion |
| [Profile562Exclusion](../../Maths/SixSpeciesClassification/Profile562Exclusion.lean) | 10 | Both conditional middle-sector exclusions, including singleton cases, actual terminal signs and face 58 signs |
| [SourceTerminalCompensation](../../Maths/SixSpeciesClassification/SourceTerminalCompensation.lean) | 13 | Original-row sign order, terminal-mass transformation, restored terminal comparison and both reduced-cone branch exclusions |
| [RowOneExtension](../../Maths/SixSpeciesClassification/RowOneExtension.lean) | 7 | Actual source 11 population sign, middle invasion/displacement order, optional-source compression and the reduced-cone exclusion |
| [PhysicalSourceEndpoint](../../Maths/SixSpeciesClassification/PhysicalSourceEndpoint.lean) | 7 | Physical endpoint bound, composed source 53 compensation, positive product coefficient and finite affine comparison |
| [FeedbackExclusion](../../Maths/SixSpeciesClassification/FeedbackExclusion.lean) | 9 | Both missing rates at 57, removal of its mass, the 30/58 mass transformation and lower-branch feedback exclusion |

## Precisely what remains outside these theorems

The combined profile A, averaged-population and profile562 theorems accept
explicit resident-coordinate data. Constructing these data for arbitrary compatible realizations requires further arguments. In particular, the averaged theorem takes its
two terminal alternatives as an explicit input; the exact proof separately
establishes why the original selected terminals reduce to those alternatives.

The other modules formalize the new implications and reduced-cone arguments,
but some earlier sign deductions, source separation and applications of the
lemmas remain separately composed in the written proofs. The source53
theorem starts with the explicit physical endpoint inequalities and algebraic
identities. It does not assert that the algebraic endpoint is an equilibrium.
The general 4e source 45/39 sectors and final actual-rate transport have not
been packaged into a single Lean exclusion theorem in this pass.

These local theorems take resident equations and growth signs as hypotheses. The original-coordinate Profile A proof derives the data it needs from the boundary dynamics. The general proof can reach the same verdict by another method. [Profile A theorem](../../Maths/SixSpeciesClassification/ProfileAUVWPermanence.lean) · [Classification](README.md)

See the [Supplementary proof and certificate methods](supplement/supplement.pdf)
and module-specific scope notes for the exact interfaces.

## Earlier verification of these seven modules

All seven modules are imported by `Maths.lean`. The integrated verifier freshly
compiles the seven modules and root, kernel-replays each addition and the
`Maths` namespace, runs the source guard and its self-test, performs the
transitive standard-axiom audit, and exercises
the negative controls for unused admissions and unrelated custom axioms.
It checks that all previously verified project sources remain byte-identical,
apart from the seven new root imports. The namespace replay checks 112 current
project modules and one preserved historical cache module. The audit covers
3,162 declarations, including 2,109 theorems, with standard axioms only.
Prior dependency objects are reused and reconciled with their earlier recorded
hashes. Existing sources are not freshly rebuilt, and the imported OAI and
third-party dependencies are not individually kernel-replayed in this pass.

Integrated verification receipt
· Final bound report
