# Feedback extension: new local steps in Lean

`Maths/SixSpeciesClassification/FeedbackExclusion.lean` formalizes nine substantive scalar lemmas from `innovate-2026-11-27/two-gap/FEEDBACK-PROOF.md`:

- The explicit positive growth guard forces `b*c>m`.
- The actual equations of support57 and the earlier source consequence `h>i` force both missing growth rates positive. The sign proof does not use the terminal row2 loss. A separate componentwise lemma proves that deleting a nonnegative-growth face preserves saturation.
- The physical source coordinates and its retained identity imply `IY>0` and the positive transfer coefficient `a*IY-H>0`.
- `transfer30_58` proves the actual replacement mass positive, the unchanged row0 identity, and weak decrease in rows1 and5. Its mass formula is written without division as `H*gamma = H*gamma28 - (a*IY-H)*eta30 - a*Iz*omega58`, equivalent to the written formula because `H>0`.
- `lower_branch_gamma` derives `Gamma>F>0` for `delta<=1` from the row0 relation and the definitions, including nonnegative feedback.
- The four-positive-summand inequality and the necessary first-cone inequality are proved separately, and `lower_branch_exclusion` combines them. The earlier source compensation and actual terminal comparisons are explicit assumptions in this combined theorem, rather than an assumed final strict product gap.

Boundary: this module does not derive the earlier source compression, sign consequences `h>i,H>0,K>0,J>0`, the upper population branch, canonical support mapping, or complete root coverage. These are distinct earlier mathematical/exact steps. It does not assert whole-class permanence or an end-to-end Lean classification.

Private fresh compilation and `leanchecker` replay are recorded in `verification.json`. Printed axiom lists use only the three standard axioms. The parent performs final import integration, source checks, and the transitive axiom audit. Shared dependency caches remain read only.
