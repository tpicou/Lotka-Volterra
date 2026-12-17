import Maths.SixSpeciesClassification.Hybrid.WallGroups
import Maths.SixSpeciesClassification.Hybrid.AdaptiveTwenty
import Maths.SixSpeciesClassification.Hybrid.Template14

/-! Remaining independent checks. No certificate or permanence theorem
for the 18 determinant masks, the portfolio mask or the 557 other keys
is assumed in the point count or in the equivalence for Points.Required. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Extra
open Points (Key PermanentKey)

def frontier : Finset Key := remainingKeys \ adaptiveRows.toFinset

theorem adaptive_subset : adaptiveRows.toFinset ⊆ remainingKeys := by
  rw [partition_remaining.1,forest_partition.1,outside_packet_partition]
  intro k hk
  exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inr
    (Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inl hk)))))))

theorem frontier_count : frontier.card = 1449 := by
  unfold frontier
  rw [Finset.card_sdiff_of_subset adaptive_subset, remaining_count, packet_counts.2.1]

theorem required_iff_frontier :
    Points.Required ↔ ∀ k ∈ frontier, PermanentKey k := by
  rw [required_iff_remaining_keys]
  constructor
  · exact fun h k hk => h k (Finset.mem_sdiff.mp hk).1
  · intro h k hk
    by_cases present : k ∈ adaptiveRows.toFinset
    · exact adaptive_resolved k (List.mem_toFinset.mp present)
    · exact h k (Finset.mem_sdiff.mpr ⟨hk,present⟩)

end Extra

/-- The first two selected five-species templates are indices 5 and 12
in the full ordered table. Template 54 is the separate pilot at index 0. -/
def remainingFive := fiveIndices.tail.tail

theorem remaining_five_count : remainingFive.length = 36 := by decide +kernel

theorem tail_of_remaining (checks : Assembly.Checked remainingFive) :
    Assembly.Checked fiveIndices.tail :=
  Assembly.add (j := 12) Template14.cycles Template14.weak_refuted (by decide +kernel) checks

/-- The exact-key form makes no demands on which permanence method to use. -/
theorem criterion_of_frontier
    (five : Assembly.Checked remainingFive)
    (other : Assembly.Checked Assembly.otherIndices)
    (points : ∀ k ∈ Extra.frontier, Points.PermanentKey k) :
    CriterionSuffices :=
  criterion_of_checks_and_keys (selected_of_tail (tail_of_remaining five)) other
    (Extra.required_iff_remaining_keys.mp (Extra.required_iff_frontier.mpr points))

/-- A more specific route, using the 18 determinant templates for 336 keys
and the optional portfolio template for 48. The remaining exact groups
have 557, 432 and 76 keys. Both kinds of real exclusions remain hypotheses. -/
theorem criterion_of_frontier_groups
    (five : Assembly.Checked remainingFive)
    (other : Assembly.Checked Assembly.otherIndices)
    (additional : Extra.Resolves Extra.splitRows)
    (cohort : ∀ k ∈ Points.cohortRemainder, Points.PermanentKey k)
    (panel : WallPanel.Required)
    (portfolio : WallInput.Required (Portfolio2028.arcs,Portfolio2028.negatives))
    (remaining : Extra.Resolves Portfolio2028.remaining) :
    CriterionSuffices :=
  criterion_of_wall_groups (tail_of_remaining five) other additional cohort panel Extra.adaptive_resolved
    portfolio remaining

open Lean Elab Command in
run_cmd do
  for decl in #[``Extra.adaptive_subset,``Extra.frontier_count,``Extra.required_iff_frontier,
      ``remaining_five_count,``tail_of_remaining,``criterion_of_frontier,``criterion_of_frontier_groups] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage
