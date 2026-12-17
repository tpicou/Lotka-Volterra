import Maths.SixSpeciesClassification.Hybrid.FirstStrongSix
import Maths.SixSpeciesClassification.Hybrid.GuardedEight

/-! Combine the six template certificates with the 927-point reduction.
All outstanding strong hypotheses are explicit. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.ProgressFirstSix
open Points (PermanentKey)
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem classification_of_pending
    (other : Assembly.Checked FirstStrongSix.otherLeft)
    (points : ∀ k ∈ LastThreePoints.pending, PermanentKey k) :
    Classification :=
  GuardedEight.classification_of_pending (FirstStrongSix.extend_other other) points

theorem classification_of_groups
    (other : Assembly.Checked FirstStrongSix.otherLeft)
    (additional : ∀ k ∈ ProgressPair.extraLeft, PermanentKey k)
    (cohort : ∀ k ∈ Progress030.rest, PermanentKey k)
    (determinants : ∀ k ∈ ProgressTrio.panel, WallOptional.Excludes k)
    (outside : ∀ k ∈ ProgressPair.outer, WallInput.Required k)
    (rest : Extra.Resolves LastThreePoints.remaining) :
    Classification :=
  GuardedEight.classification_of_groups (FirstStrongSix.extend_other other)
    additional cohort determinants outside rest

open Lean Elab Command in
run_cmd do
  for decl in #[``classification_of_pending, ``classification_of_groups] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.ProgressFirstSix
