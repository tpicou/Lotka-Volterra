import Maths.SixSpeciesClassification.Hybrid.PositiveFrontier
import Maths.SixSpeciesClassification.Hybrid.ExtraWeak11

/-! ExtraWeak11 is step 23 of the original 85 and position 11 of the
selected 73. It covers 108 distinct keys at indices 107 through 214
of the 557-key table. All masks are compared in full. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Extra
open Points (Key PermanentKey)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def applied : Finset Key := ExtraWeak11.keys.toFinset
def extraLeft : Finset Key := splitKeys \ applied
def pending : Finset Key := frontier \ applied

theorem segment :
    splitRows = splitRows.take 107 ++ (ExtraWeak11.keys ++ splitRows.drop 215) ∧
    ExtraWeak11.keys.length = 108 := by decide +kernel

theorem applied_count : applied.card = 108 := by
  have nd := splitRows_nodup
  rw [segment.1] at nd
  exact (List.toFinset_card_of_nodup
    (List.nodup_append.mp (List.nodup_append.mp nd).2.1).1).trans segment.2

theorem applied_subset : applied ⊆ splitKeys := by
  intro k hk
  apply List.mem_toFinset.mpr
  rw [segment.1]
  exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl (List.mem_toFinset.mp hk))))

theorem split_disjoint_cohort : Disjoint splitKeys Points.cohortRemainder := by
  apply Finset.disjoint_left.mpr
  intro k hk hc
  exact Finset.disjoint_left.mp partition_remaining.2 hk
    (by rw [forest_partition.1]; exact Finset.mem_union.mpr (.inl hc))

theorem split_subset_frontier : splitKeys ⊆ frontier := by
  intro k hk
  apply Finset.mem_sdiff.mpr
  refine ⟨by rw [partition_remaining.1]; exact Finset.mem_union.mpr (.inl hk),?_⟩
  intro present
  apply Finset.disjoint_left.mp partition_remaining.2 hk
  rw [forest_partition.1,outside_packet_partition]
  exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inr
    (Finset.mem_union.mpr (.inl present)))))

theorem counts : extraLeft.card = 449 ∧ pending.card = 1341 := by
  unfold extraLeft pending
  rw [Finset.card_sdiff_of_subset applied_subset,
    Finset.card_sdiff_of_subset (applied_subset.trans split_subset_frontier),
    split_count, frontier_count, applied_count]
  exact ⟨rfl,rfl⟩

private theorem remove_applied (ks : Finset Key) :
    (∀ k ∈ ks, PermanentKey k) ↔ ∀ k ∈ ks \ applied, PermanentKey k := by
  constructor
  · exact fun h k hk => h k (Finset.mem_sdiff.mp hk).1
  · intro h k hk
    by_cases present : k ∈ applied
    · exact ExtraWeak11.resolved k (List.mem_toFinset.mp present)
    · exact h k (Finset.mem_sdiff.mpr ⟨hk,present⟩)

theorem required_iff_pending :
    Points.Required ↔ ∀ k ∈ pending, PermanentKey k :=
  required_iff_frontier.trans (remove_applied frontier)

theorem split_iff_left :
    Resolves splitRows ↔ ∀ k ∈ extraLeft, PermanentKey k := by
  rw [extraLeft,← remove_applied,splitKeys]
  simp only [Resolves,List.mem_toFinset]

theorem criterion_of_progress
    (five : Assembly.Checked remainingFive)
    (other : Assembly.Checked Assembly.otherIndices)
    (additional : ∀ k ∈ extraLeft, PermanentKey k)
    (cohort : ∀ k ∈ Points.cohortRemainder, PermanentKey k)
    (panel : WallPanel.Required)
    (portfolio : WallInput.Required (Portfolio2028.arcs,Portfolio2028.negatives))
    (remaining : Resolves Portfolio2028.remaining) :
    CriterionSuffices :=
  criterion_of_frontier_groups five other (split_iff_left.mpr additional) cohort
    panel portfolio remaining

open Lean Elab Command in
run_cmd do
  for decl in #[``segment,``applied_count,``applied_subset,``split_disjoint_cohort,``split_subset_frontier,
      ``counts,``required_iff_pending,``split_iff_left,``criterion_of_progress] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Extra
