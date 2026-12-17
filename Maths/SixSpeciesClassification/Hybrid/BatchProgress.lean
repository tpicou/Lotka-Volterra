import Maths.SixSpeciesClassification.Hybrid.ExtraProgress
import Maths.SixSpeciesClassification.Hybrid.CohortFrontier001
import Maths.SixSpeciesClassification.Hybrid.Template626

/-! The combined point obligation. The 108 extra keys are outside the
680-class cohort, while all thirteen new two-loss keys are inside. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.BatchProgress
open Points (Key PermanentKey)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem fresh_subset : CohortProgress001.keys.toFinset ⊆ Extra.pending := by
  intro k hk
  have hc := CohortProgress001.subset_remainder hk
  exact Finset.mem_sdiff.mpr ⟨CohortFrontier001.cohort_subset hc,
    fun h => Finset.disjoint_left.mp Extra.split_disjoint_cohort (Extra.applied_subset h) hc⟩

def pending : Finset Key := Extra.pending \ CohortProgress001.keys.toFinset

theorem pending_count : pending.card = 1328 := by
  unfold pending
  rw [Finset.card_sdiff_of_subset fresh_subset, Extra.counts.2,
    List.toFinset_card_of_nodup CohortProgress001.checked.2.1, CohortProgress001.checked.1]

theorem required_iff_pending :
    Points.Required ↔ ∀ k ∈ pending, PermanentKey k := by
  rw [Extra.required_iff_pending]
  constructor
  · exact fun h k hk => h k (Finset.mem_sdiff.mp hk).1
  · intro h k hk
    by_cases present : k ∈ CohortProgress001.keys.toFinset
    · exact CohortProgress001.resolved k present
    · exact h k (Finset.mem_sdiff.mpr ⟨hk,present⟩)

def fiveLeft := remainingFive.tail

theorem five_count : fiveLeft.length = 35 := by decide +kernel

theorem extend_five (checks : Assembly.Checked fiveLeft) :
    Assembly.Checked remainingFive :=
  Assembly.add (j := 24) Template626.cycles Template626.weak_refuted (by decide +kernel) checks

theorem criterion_of_pending
    (five : Assembly.Checked fiveLeft)
    (other : Assembly.Checked Assembly.otherIndices)
    (points : ∀ k ∈ pending, PermanentKey k) :
    CriterionSuffices :=
  criterion_of_frontier (extend_five five) other
    (Extra.required_iff_frontier.mp (required_iff_pending.mpr points))

theorem criterion_of_groups
    (five : Assembly.Checked fiveLeft)
    (other : Assembly.Checked Assembly.otherIndices)
    (additional : ∀ k ∈ Extra.extraLeft, PermanentKey k)
    (cohort : ∀ k ∈ CohortProgress001.rest, PermanentKey k)
    (panel : WallPanel.Required)
    (portfolio : WallInput.Required (Portfolio2028.arcs,Portfolio2028.negatives))
    (remaining : Extra.Resolves Portfolio2028.remaining) :
    CriterionSuffices :=
  Extra.criterion_of_progress (extend_five five) other additional
    (CohortProgress001.cohort_iff.mpr cohort) panel portfolio remaining

open Lean Elab Command in
run_cmd do
  for decl in #[``fresh_subset,``pending_count,``required_iff_pending,``five_count,
      ``extend_five,``criterion_of_pending,``criterion_of_groups] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.BatchProgress
