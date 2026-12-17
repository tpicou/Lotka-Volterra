import Maths.SixSpeciesClassification.Hybrid.ExtraProgress
import Maths.SixSpeciesClassification.Hybrid.CohortFrontier002
import Maths.SixSpeciesClassification.Hybrid.BatchProgress
import Maths.SixSpeciesClassification.Hybrid.Template52
import Maths.SixSpeciesClassification.Hybrid.Template1

/-! The combined point obligation. The 108 extra keys are outside the
680-class cohort, while all seventeen new two-loss keys are inside. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.BatchProgress002
open Points (Key PermanentKey)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem fresh_subset : CohortProgress002.keys.toFinset ⊆ Extra.pending := by
  intro k hk
  have hc := CohortProgress002.subset_remainder hk
  exact Finset.mem_sdiff.mpr ⟨CohortFrontier002.cohort_subset hc,
    fun h => Finset.disjoint_left.mp Extra.split_disjoint_cohort (Extra.applied_subset h) hc⟩

def pending : Finset Key := Extra.pending \ CohortProgress002.keys.toFinset

theorem pending_count : pending.card = 1324 := by
  unfold pending
  rw [Finset.card_sdiff_of_subset fresh_subset, Extra.counts.2,
    List.toFinset_card_of_nodup CohortProgress002.checked.2.1, CohortProgress002.checked.1]

theorem required_iff_pending :
    Points.Required ↔ ∀ k ∈ pending, PermanentKey k := by
  rw [Extra.required_iff_pending]
  constructor
  · exact fun h k hk => h k (Finset.mem_sdiff.mp hk).1
  · intro h k hk
    by_cases present : k ∈ CohortProgress002.keys.toFinset
    · exact CohortProgress002.resolved k present
    · exact h k (Finset.mem_sdiff.mpr ⟨hk,present⟩)

def fiveLeft := BatchProgress.fiveLeft.tail.tail

theorem five_count : fiveLeft.length = 33 := by decide +kernel

theorem extend_five (checks : Assembly.Checked fiveLeft) :
    Assembly.Checked remainingFive :=
  BatchProgress.extend_five
    (Assembly.add (j := 28) Template52.cycles Template52.weak_refuted (by decide +kernel)
      (Assembly.add (j := 32) Template1.cycles Template1.weak_refuted (by decide +kernel) checks))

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
    (cohort : ∀ k ∈ CohortProgress002.rest, PermanentKey k)
    (panel : WallPanel.Required)
    (portfolio : WallInput.Required (Portfolio2028.arcs,Portfolio2028.negatives))
    (remaining : Extra.Resolves Portfolio2028.remaining) :
    CriterionSuffices :=
  Extra.criterion_of_progress (extend_five five) other additional
    (CohortProgress002.cohort_iff.mpr cohort) panel portfolio remaining

open Lean Elab Command in
run_cmd do
  for decl in #[``fresh_subset,``pending_count,``required_iff_pending,``five_count,
      ``extend_five,``criterion_of_pending,``criterion_of_groups] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.BatchProgress002
