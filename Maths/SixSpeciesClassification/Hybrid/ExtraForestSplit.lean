import Maths.SixSpeciesClassification.Hybrid.ExtraSplit
import Maths.SixSpeciesClassification.Hybrid.ForestPoints

/-! Eight forest keys in the complement of all 73 additional assignments.
The only undischarged permanence premise in the reduction to 912 keys is
the exact additional list. This file can be checked before ExtraInventory. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Extra
open Points (Key PermanentKey)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def forestKeys : Finset Key := ForestPoints.keys.toFinset
def outsideAfterForest : Finset Key := outsideRemainder \ forestKeys
def afterForest : Finset Key := afterSplit \ forestKeys

/-- There are only eight lookup keys. Check the source lists directly
to avoid ever evaluating the large derived finset differences. -/
private theorem checked_forest :
    ∀ k ∈ ForestPoints.keys, k ∈ Points.keys.toList ∧ k ∉ WeakInventory.keys ∧
      k ∉ CertificateOrbits.keys ∧ k ∉ splitRows := by
  decide +kernel

theorem forest_subset_outside_remainder : forestKeys ⊆ outsideRemainder := by
  intro k hk
  obtain ⟨hp,hw,hc,hs⟩ := checked_forest k (List.mem_toFinset.mp hk)
  exact Finset.mem_sdiff.mpr ⟨Points.mem_outside_cohort.mpr
    ⟨Points.mem_residual.mpr ⟨hp,hw⟩,hc⟩,fun h => hs (List.mem_toFinset.mp h)⟩

theorem forest_subset_after_split : forestKeys ⊆ afterSplit := by
  intro k hk
  rw [split_partition.1]
  exact Finset.mem_union.mpr (Or.inr (forest_subset_outside_remainder hk))

theorem forest_count : forestKeys.card = 8 :=
  (List.toFinset_card_of_nodup ForestPoints.distinct.1).trans ForestPoints.distinct.2

theorem outside_after_forest_count : outsideAfterForest.card = 480 := by
  unfold outsideAfterForest
  rw [Finset.card_sdiff_of_subset forest_subset_outside_remainder,
    outside_remainder_count,forest_count]

theorem after_forest_count : afterForest.card = 912 := by
  unfold afterForest
  rw [Finset.card_sdiff_of_subset forest_subset_after_split,after_split_count,forest_count]

theorem forest_partition :
    afterForest = Points.cohortRemainder ∪ outsideAfterForest ∧
    Disjoint Points.cohortRemainder outsideAfterForest := by
  have separate {k : Key} (hi : k ∈ Points.cohortRemainder) (ho : k ∈ outsideRemainder) :
      False := Finset.disjoint_left.mp split_partition.2 hi ho
  constructor
  · apply Finset.ext
    intro k
    unfold afterForest outsideAfterForest
    rw [split_partition.1,Finset.mem_sdiff,Finset.mem_union,Finset.mem_union,
      Finset.mem_sdiff]
    constructor
    · rintro ⟨(inside | outside),miss⟩
      · exact Or.inl inside
      · exact Or.inr ⟨outside,miss⟩
    · rintro (inside | ⟨outside,miss⟩)
      · exact ⟨Or.inl inside,fun h => separate inside (forest_subset_outside_remainder h)⟩
      · exact ⟨Or.inr outside,miss⟩
  · exact Finset.disjoint_left.mpr fun _ hi ho => separate hi (Finset.mem_sdiff.mp ho).1

theorem forest_counts :
    outsideRemainder.card = 488 ∧ forestKeys.card = 8 ∧
    outsideAfterForest.card = 480 ∧ Points.cohortRemainder.card = 432 ∧
    afterForest.card = 912 :=
  ⟨outside_remainder_count,forest_count,outside_after_forest_count,
    Points.cohort_remainder_count,after_forest_count⟩

/-- The eight unconditional forest proofs already apply, independently
of the additional weak-cycle proofs. -/
theorem required_iff_split_and_forest :
    Points.Required ↔ Resolves splitRows ∧
      (∀ k ∈ Points.cohortRemainder, PermanentKey k) ∧
      (∀ k ∈ outsideAfterForest, PermanentKey k) := by
  rw [required_iff_split]
  constructor
  · rintro ⟨p,inside,outside⟩
    exact ⟨p,inside,fun k hk => outside k (Finset.mem_sdiff.mp hk).1⟩
  · rintro ⟨p,inside,rest⟩
    refine ⟨p,inside,?_⟩
    intro k hk
    by_cases found : k ∈ forestKeys
    · exact ForestPoints.resolved k (List.mem_toFinset.mp found)
    · exact rest k (Finset.mem_sdiff.mpr ⟨hk,found⟩)

theorem required_iff_forest_groups (proved : Resolves splitRows) :
    Points.Required ↔
      (∀ k ∈ Points.cohortRemainder, PermanentKey k) ∧
      (∀ k ∈ outsideAfterForest, PermanentKey k) :=
  required_iff_split_and_forest.trans ⟨And.right,fun h => ⟨proved,h⟩⟩

theorem required_iff_after_forest (proved : Resolves splitRows) :
    Points.Required ↔ ∀ k ∈ afterForest, PermanentKey k := by
  rw [required_iff_forest_groups proved,forest_partition.1]
  constructor
  · rintro ⟨inside,outside⟩ k hk
    exact (Finset.mem_union.mp hk).elim (inside k) (outside k)
  · intro rest
    exact ⟨fun k h => rest k (Finset.mem_union.mpr (Or.inl h)),
      fun k h => rest k (Finset.mem_union.mpr (Or.inr h))⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``forest_subset_outside_remainder, ``forest_subset_after_split,
      ``forest_partition, ``forest_counts, ``required_iff_split_and_forest,
      ``required_iff_forest_groups, ``required_iff_after_forest] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Extra
