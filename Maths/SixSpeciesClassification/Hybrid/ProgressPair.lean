import Maths.SixSpeciesClassification.Hybrid.WallPairFresh
import Maths.SixSpeciesClassification.Hybrid.WallPair

/-! Apply both templates, including the two matches in the earlier split. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.ProgressPair
open Points (Key PermanentKey)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

theorem required_iff_pending :
    Points.Required ↔ ∀ k ∈ pending, PermanentKey k := by
  rw [Progress1435.required_iff_pending]
  constructor
  · exact fun h k hk => h k (Finset.mem_sdiff.mp hk).1
  · intro h k hk
    by_cases mem : k ∈ added
    · exact WallPair.resolved k (List.mem_toFinset.mp mem)
    · exact h k (Finset.mem_sdiff.mpr ⟨hk,mem⟩)

theorem extend_outer (remaining : ∀ k ∈ outer, WallInput.Required k) :
    ∀ k ∈ Progress1435.outer, WallInput.Required k := by
  intro k hk
  by_cases h : k = (Wall1201Keys.arcs,Wall1201Keys.negatives)
  · rw [h]
    exact Wall1201.required
  by_cases h' : k = (Wall421Keys.arcs,Wall421Keys.negatives)
  · rw [h']
    exact Wall421.required
  exact remaining k (List.mem_filter.mpr ⟨hk,decide_eq_true ⟨h,h'⟩⟩)

theorem extend_extra (additional : ∀ k ∈ extraLeft, PermanentKey k) :
    ∀ k ∈ Progress2028.extraLeft, PermanentKey k := by
  intro k hk
  by_cases h : k ∈ Wall421Keys.extraKeys.toFinset
  · apply Wall421.resolved
    change k ∈ Wall421Keys.keys
    rw [Wall421Keys.partition]
    exact List.mem_append.mpr (.inr (List.mem_toFinset.mp h))
  exact additional k (Finset.mem_sdiff.mpr ⟨hk,h⟩)

theorem criterion_of_pending
    (five : Assembly.Checked Progress126.fiveLeft)
    (other : Assembly.Checked Assembly.otherIndices)
    (points : ∀ k ∈ pending, PermanentKey k) :
    CriterionSuffices :=
  Progress126.criterion_of_pending five other
    (Progress1435.required_iff_pending.mp (required_iff_pending.mpr points))

theorem criterion_of_groups
    (five : Assembly.Checked Progress126.fiveLeft)
    (other : Assembly.Checked Assembly.otherIndices)
    (additional : ∀ k ∈ extraLeft, PermanentKey k)
    (cohort : ∀ k ∈ Progress030.rest, PermanentKey k)
    (determinants : ∀ k ∈ ProgressTrio.panel, WallOptional.Excludes k)
    (outside : ∀ k ∈ outer, WallInput.Required k)
    (remaining : Extra.Resolves Outer66.remaining) :
    CriterionSuffices :=
  Progress126.criterion_of_groups five other (extend_extra additional) cohort determinants
    (extend_outer outside) remaining

open Lean Elab Command in
run_cmd do
  for decl in #[``required_iff_pending, ``extend_outer, ``extend_extra, ``criterion_of_pending, ``criterion_of_groups] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.ProgressPair
