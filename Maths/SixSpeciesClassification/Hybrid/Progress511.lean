import Maths.SixSpeciesClassification.Hybrid.Progress126
import Maths.SixSpeciesClassification.Hybrid.TemplatesSelected

/-! The selected template proof discharges the entire remaining five-species
list of Progress126. The other templates and exact keys are still separate. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Progress511
open Points (PermanentKey)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

theorem selected_suffix : fiveIndices = fiveIndices.take 20 ++ Progress126.fiveLeft := by
  decide +kernel

theorem suffix_count : Progress126.fiveLeft.length = 18 := Progress126.five_count

def fiveLeft := Progress126.fiveLeft.drop 18

theorem five_count : fiveLeft.length = 0 := by decide +kernel

theorem extend_five : Assembly.Checked Progress126.fiveLeft := by
  intro j hj
  apply Assembly.selected_templates j
  rw [selected_suffix]
  exact List.mem_append.mpr (Or.inr hj)

theorem criterion_of_pending
    (other : Assembly.Checked Assembly.otherIndices)
    (points : ∀ k ∈ Progress1435.pending, PermanentKey k) :
    CriterionSuffices :=
  Progress126.criterion_of_pending extend_five other points

theorem criterion_of_groups
    (other : Assembly.Checked Assembly.otherIndices)
    (additional : ∀ k ∈ Progress2028.extraLeft, PermanentKey k)
    (cohort : ∀ k ∈ Progress030.rest, PermanentKey k)
    (determinants : ∀ k ∈ ProgressTrio.panel, WallOptional.Excludes k)
    (outer : ∀ k ∈ Progress1435.outer, WallInput.Required k)
    (remaining : Extra.Resolves Outer66.remaining) :
    CriterionSuffices :=
  Progress126.criterion_of_groups extend_five other additional cohort determinants outer remaining

open Lean Elab Command in
run_cmd do
  for decl in #[``selected_suffix, ``suffix_count, ``five_count, ``extend_five, ``criterion_of_pending, ``criterion_of_groups] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Progress511
