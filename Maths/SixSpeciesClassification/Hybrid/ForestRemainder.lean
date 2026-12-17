import Maths.SixSpeciesClassification.Hybrid.ExtraForestSplit

/-! The unconditional reduction uses the 505 weak assignments, 248
cohort keys and eight forest keys. It does not use any of the proposed
557 extra assignments as a permanence hypothesis. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Extra
open Points (Key PermanentKey)

def remainingKeys : Finset Key := Points.afterVerified \ forestKeys

theorem forest_subset_after_verified : forestKeys ⊆ Points.afterVerified :=
  fun _ h => (Finset.mem_sdiff.mp (forest_subset_after_split h)).1

theorem remaining_count : remainingKeys.card = 1469 := by
  unfold remainingKeys
  rw [Finset.card_sdiff_of_subset forest_subset_after_verified,
    Points.after_verified_count, forest_count]

theorem required_iff_remaining_keys :
    Points.Required ↔ ∀ k ∈ remainingKeys, PermanentKey k := by
  rw [Points.required_iff_after_verified]
  constructor
  · exact fun h k hk => h k (Finset.mem_sdiff.mp hk).1
  · intro h k hk
    by_cases inTrees : k ∈ forestKeys
    · exact ForestPoints.resolved k (List.mem_toFinset.mp inTrees)
    · exact h k (Finset.mem_sdiff.mpr ⟨hk,inTrees⟩)

theorem partition_remaining :
    remainingKeys = splitKeys ∪ afterForest ∧ Disjoint splitKeys afterForest := by
  have separate {k} (h : k ∈ splitKeys) (hf : k ∈ forestKeys) : False :=
    (Finset.mem_sdiff.mp (forest_subset_after_split hf)).2 h
  constructor
  · apply Finset.ext
    intro k
    constructor
    · intro hk
      obtain ⟨ha,hf⟩ := Finset.mem_sdiff.mp hk
      by_cases present : k ∈ splitKeys
      · exact Finset.mem_union.mpr (Or.inl present)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨ha,present⟩,hf⟩))
    · intro hk
      rcases Finset.mem_union.mp hk with h | h
      · exact Finset.mem_sdiff.mpr ⟨split_subset_after_verified h,separate h⟩
      · obtain ⟨hs,hf⟩ := Finset.mem_sdiff.mp h
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hs).1,hf⟩
  · exact Finset.disjoint_left.mpr fun _ hs ha =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha).1).2 hs

open Lean Elab Command in
run_cmd do
  for decl in #[``forest_subset_after_verified, ``remaining_count, ``required_iff_remaining_keys,
      ``partition_remaining] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Extra
