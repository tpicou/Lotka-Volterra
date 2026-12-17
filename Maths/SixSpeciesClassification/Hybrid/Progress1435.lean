import Maths.SixSpeciesClassification.Hybrid.Wall1435Permanent
import Maths.SixSpeciesClassification.Hybrid.Wall1435Fresh

/-! Apply 1435 to the pending list and discharge one of the fourteen
real hypotheses from the optional-templates reduction. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Progress1435
open Points (PermanentKey)
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

theorem required_iff_pending :
    Points.Required ↔ ∀ k ∈ pending, PermanentKey k := by
  rw [Progress2028.required_iff_pending]
  constructor
  · exact fun h k hk => h k (Finset.mem_sdiff.mp hk).1
  · intro h k hk
    by_cases mem : k ∈ added
    · exact Wall1435.resolved k (List.mem_toFinset.mp mem)
    · exact h k (Finset.mem_sdiff.mpr ⟨hk,mem⟩)

theorem extend_outer (remaining : ∀ k ∈ outer, WallInput.Required k) : Outer66.Required := by
  intro k hk
  by_cases h : k = (Wall1435Keys.arcs,Wall1435Keys.negatives)
  · rw [h]
    exact Wall1435.required
  exact remaining k (List.mem_filter.mpr ⟨hk,decide_eq_true h⟩)

theorem criterion_of_pending
    (five : Assembly.Checked Progress552.fiveLeft)
    (other : Assembly.Checked Assembly.otherIndices)
    (points : ∀ k ∈ pending, PermanentKey k) :
    CriterionSuffices :=
  Progress552.criterion_of_pending five other
    (Progress2028.required_iff_pending.mp (required_iff_pending.mpr points))

theorem criterion_of_groups
    (five : Assembly.Checked Progress552.fiveLeft)
    (other : Assembly.Checked Assembly.otherIndices)
    (additional : ∀ k ∈ Progress2028.extraLeft, PermanentKey k)
    (cohort : ∀ k ∈ Progress030.rest, PermanentKey k)
    (determinants : ∀ k ∈ ProgressTrio.panel, WallOptional.Excludes k)
    (outside : ∀ k ∈ outer, WallInput.Required k)
    (remaining : Extra.Resolves Outer66.remaining) :
    CriterionSuffices :=
  Progress552.criterion_of_groups five other additional cohort determinants (extend_outer outside) remaining

open Lean Elab Command in
run_cmd do
  for decl in #[``required_iff_pending,``extend_outer,``criterion_of_pending,``criterion_of_groups] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Progress1435
