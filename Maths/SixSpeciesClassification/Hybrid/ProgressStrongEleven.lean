import Maths.SixSpeciesClassification.Hybrid.NextStrongEleven
import Maths.SixSpeciesClassification.Hybrid.ProgressIsolated

namespace Maths.SixSpeciesClassification.Hybrid.Coverage.ProgressStrongEleven
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

open Points (PermanentKey)

theorem classification_of_pending
    (other : Assembly.Checked NextStrongEleven.otherLeft)
    (points : ∀ k ∈ ProgressIsolated.pending, PermanentKey k) :
    Classification :=
  ProgressIsolated.classification_of_pending (NextStrongEleven.extend_other other) points

theorem classification_of_groups
    (other : Assembly.Checked NextStrongEleven.otherLeft)
    (additional : ∀ k ∈ DriverSeven.extraLeft, PermanentKey k)
    (cohort : ∀ k ∈ IsolatedCohort.rest, PermanentKey k)
    (determinants : ∀ k ∈ ProgressTrio.panel, WallOptional.Excludes k)
    (outside : ∀ k ∈ ProgressPair.outer, WallInput.Required k) :
    Classification :=
  ProgressIsolated.classification_of_groups (NextStrongEleven.extend_other other)
    additional cohort determinants outside

open Lean Elab Command in
run_cmd do
  for decl in #[``classification_of_pending, ``classification_of_groups] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.ProgressStrongEleven
