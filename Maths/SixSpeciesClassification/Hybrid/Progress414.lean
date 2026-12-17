import Maths.SixSpeciesClassification.Hybrid.BatchProgress003
import Maths.SixSpeciesClassification.Hybrid.Wall414Permanent
import Maths.SixSpeciesClassification.Hybrid.Template90
import Maths.SixSpeciesClassification.Hybrid.Template617
import Maths.SixSpeciesClassification.Hybrid.Template716
import Maths.SixSpeciesClassification.Hybrid.Template92
import Maths.SixSpeciesClassification.Hybrid.Template699
import Maths.SixSpeciesClassification.Hybrid.Template120
import Maths.SixSpeciesClassification.Hybrid.Template131
import Maths.SixSpeciesClassification.Hybrid.Template649

/-! Remove exactly the 95 keys handled by the optional 414 proof. No other
optional determinant or compensated-mixture exclusion is assumed here.
The last two theorems list remaining hypotheses for the general criterion. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Progress414
open Points (Key PermanentKey)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def added : Finset Key := Wall414.keys.toFinset
def pending : Finset Key := BatchProgress003.pending \ added

theorem added_count : added.card = 95 :=
  (List.toFinset_card_of_nodup Wall414.checked.2).trans Wall414.checked.1

theorem included : added ⊆ Extra.determinantRows.toFinset := by
  intro k hk
  apply List.mem_toFinset.mpr
  rw [← WallPanel.assigned_keys]
  exact Wall414.member (List.mem_toFinset.mp hk)

theorem remaining_determinants :
    (Extra.determinantRows.toFinset \ added).card = 241 := by
  rw [Finset.card_sdiff_of_subset included,Extra.packet_counts.1,added_count]

theorem added_subset : added ⊆ BatchProgress003.pending := by
  intro k hk
  have det := included hk
  have outside : k ∈ Extra.outsideAfterForest := by
    rw [Extra.outside_packet_partition]
    exact Finset.mem_union.mpr (.inl det)
  have post : k ∈ Extra.afterForest := by
    rw [Extra.forest_partition.1]
    exact Finset.mem_union.mpr (.inr outside)
  have remaining : k ∈ Extra.remainingKeys := by
    rw [Extra.partition_remaining.1]
    exact Finset.mem_union.mpr (.inr post)
  have frontier : k ∈ Extra.frontier :=
    Finset.mem_sdiff.mpr ⟨remaining,Finset.disjoint_left.mp Extra.packet_disjoint.1 det⟩
  have pending0 : k ∈ Extra.pending :=
    Finset.mem_sdiff.mpr ⟨frontier,fun h =>
      Finset.disjoint_left.mp Extra.partition_remaining.2 (Extra.applied_subset h) post⟩
  exact Finset.mem_sdiff.mpr ⟨pending0,fun h =>
    Finset.disjoint_left.mp Extra.forest_partition.2
      (BatchProgress003.subset_remainder h) outside⟩

theorem pending_count : pending.card = 1224 := by
  unfold pending
  rw [Finset.card_sdiff_of_subset added_subset,BatchProgress003.pending_count,added_count]

theorem required_iff_pending :
    Points.Required ↔ ∀ k ∈ pending, PermanentKey k := by
  rw [BatchProgress003.required_iff_pending]
  constructor
  · exact fun h k hk => h k (Finset.mem_sdiff.mp hk).1
  · intro h k hk
    by_cases present : k ∈ added
    · exact Wall414.resolved k (List.mem_toFinset.mp present)
    · exact h k (Finset.mem_sdiff.mpr ⟨hk,present⟩)

def fiveLeft := BatchProgress003.fiveLeft.tail.tail.tail.tail.tail.tail.tail.tail

theorem five_count : fiveLeft.length = 22 := by decide +kernel

theorem extend_five (checks : Assembly.Checked fiveLeft) :
    Assembly.Checked BatchProgress003.fiveLeft :=
  Assembly.add (j := 83) Template90.cycles Template90.weak_refuted (by decide +kernel)
    (Assembly.add (j := 86) Template617.cycles Template617.weak_refuted (by decide +kernel)
      (Assembly.add (j := 88) Template716.cycles Template716.weak_refuted (by decide +kernel)
        (Assembly.add (j := 89) Template92.cycles Template92.weak_refuted (by decide +kernel)
          (Assembly.add (j := 95) Template699.cycles Template699.weak_refuted (by decide +kernel)
            (Assembly.add (j := 118) Template120.cycles Template120.weak_refuted (by decide +kernel)
              (Assembly.add (j := 127) Template131.cycles Template131.weak_refuted (by decide +kernel)
                (Assembly.add (j := 128) Template649.cycles Template649.weak_refuted (by decide +kernel) checks)))))))

theorem criterion_of_pending
    (five : Assembly.Checked fiveLeft)
    (other : Assembly.Checked Assembly.otherIndices)
    (points : ∀ k ∈ pending, PermanentKey k) :
    CriterionSuffices :=
  BatchProgress003.criterion_of_pending (extend_five five) other
    (BatchProgress003.required_iff_pending.mp (required_iff_pending.mpr points))

theorem criterion_of_groups
    (five : Assembly.Checked fiveLeft)
    (other : Assembly.Checked Assembly.otherIndices)
    (additional : ∀ k ∈ Extra.extraLeft, PermanentKey k)
    (cohort : ∀ k ∈ BatchProgress003.rest, PermanentKey k)
    (panel : ∀ k ∈ WallPanel.panel.tail, WallOptional.Excludes k)
    (portfolio : WallInput.Required (Portfolio2028.arcs,Portfolio2028.negatives))
    (outer : Outer66.Required)
    (remaining : Extra.Resolves Outer66.remaining) :
    CriterionSuffices :=
  BatchProgress003.criterion_of_groups (extend_five five) other additional cohort
    (Wall414.panel_tail Trace414.excludes panel) portfolio outer remaining

open Lean Elab Command in
run_cmd do
  for decl in #[``added_count,``included,``remaining_determinants,``added_subset,``pending_count,
      ``required_iff_pending,``five_count,``extend_five,``criterion_of_pending,``criterion_of_groups] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Progress414
