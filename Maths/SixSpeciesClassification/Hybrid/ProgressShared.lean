import Maths.SixSpeciesClassification.Hybrid.ProgressPair
import Maths.SixSpeciesClassification.Hybrid.Progress511
import Maths.SixSpeciesClassification.Hybrid.ReducibleClassification

/-! Combine the exact point reduction with all 38 shared templates.
The remaining hypotheses are explicit in each theorem. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.ProgressShared
open Points (PermanentKey)
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

theorem criterion_of_pending
    (other : Assembly.Checked Assembly.otherIndices)
    (points : ∀ k ∈ ProgressPair.pending, PermanentKey k) :
    CriterionSuffices :=
  ProgressPair.criterion_of_pending Progress511.extend_five other points

theorem criterion_of_groups
    (other : Assembly.Checked Assembly.otherIndices)
    (additional : ∀ k ∈ ProgressPair.extraLeft, PermanentKey k)
    (cohort : ∀ k ∈ Progress030.rest, PermanentKey k)
    (determinants : ∀ k ∈ ProgressTrio.panel, WallOptional.Excludes k)
    (outside : ∀ k ∈ ProgressPair.outer, WallInput.Required k)
    (remaining : Extra.Resolves Outer66.remaining) :
    CriterionSuffices :=
  ProgressPair.criterion_of_groups Progress511.extend_five other
    additional cohort determinants outside remaining

theorem classification_of_pending
    (other : Assembly.Checked Assembly.otherIndices)
    (points : ∀ k ∈ ProgressPair.pending, PermanentKey k) :
    Classification :=
  classification_of_cycle_necessity_and_sufficiency HKS.cycle_necessity
    (criterion_of_pending other points)

theorem classification_of_groups
    (other : Assembly.Checked Assembly.otherIndices)
    (additional : ∀ k ∈ ProgressPair.extraLeft, PermanentKey k)
    (cohort : ∀ k ∈ Progress030.rest, PermanentKey k)
    (determinants : ∀ k ∈ ProgressTrio.panel, WallOptional.Excludes k)
    (outside : ∀ k ∈ ProgressPair.outer, WallInput.Required k)
    (remaining : Extra.Resolves Outer66.remaining) :
    Classification :=
  classification_of_cycle_necessity_and_sufficiency HKS.cycle_necessity
    (criterion_of_groups other additional cohort determinants outside remaining)

open Lean Elab Command in
run_cmd do
  for decl in #[``criterion_of_pending, ``criterion_of_groups, ``classification_of_pending,
      ``classification_of_groups] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.ProgressShared
