import Maths.SixSpeciesClassification.Hybrid.CoveragePoints
import Maths.SixSpeciesClassification.Hybrid.WeakInventory
import Mathlib.Data.Finset.Card

/-! Remove the seven weak-template assignments from the exact point obligations.
The comparison uses the original support and sign masks, without relabeling.
The count is for distinct signed keys, independent of the number of ordered
point witnesses referring to each key. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Points

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def pointKeys : Finset Key := keys.toList.toFinset
def weakKeys : Finset Key := WeakInventory.keys.toFinset
def residualKeys : Finset Key := pointKeys \ weakKeys

/-- The obligations left after invoking the seven weak-template proofs. -/
def ResidualRequired : Prop := ∀ k ∈ residualKeys, PermanentKey k

/-- Splitting the checks bounds the number of comparisons. Equality of
buckets never substitutes for equality of the two signed masks. -/
private def bucket (k : Key) : Fin 37 := Fin.ofNat 37 (k.1 + 7*k.2)

private def part (xs : List Key) (i : Fin 37) : List Key :=
  xs.filter fun k => bucket k == i

private theorem self_mem {k : Key} {xs : List Key} (hk : k ∈ xs) :
    k ∈ part xs (bucket k) :=
  List.mem_filter.mpr ⟨hk, beq_self_eq_true _⟩

private theorem nodup_of_parts (xs : List Key) (h : ∀ i, (part xs i).Nodup) :
    xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    refine List.nodup_cons.mpr ⟨?_, ih ?_⟩
    · intro hx
      have hn := h (bucket x)
      unfold part at hn
      simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte] at hn
      exact (List.nodup_cons.mp hn).1 (self_mem hx)
    · intro i
      have hn := h i
      unfold part at hn ⊢
      rw [List.filter_cons] at hn
      split at hn
      · exact (List.nodup_cons.mp hn).2
      · exact hn

private theorem verified_part (i : Fin 37) :
    (part keys.toList i).Nodup ∧
    ∀ k ∈ part WeakInventory.keys i, k ∈ part keys.toList i := by
  fin_cases i <;> (as_aux_lemma => decide +kernel)

theorem point_keys_nodup : keys.toList.Nodup :=
  nodup_of_parts _ fun i => (verified_part i).1

theorem weak_keys_subset : weakKeys ⊆ pointKeys := by
  intro k hk
  have h : k ∈ WeakInventory.keys := List.mem_toFinset.mp hk
  have hi := (verified_part (bucket k)).2 k (self_mem h)
  unfold part at hi
  exact List.mem_toFinset.mpr (List.mem_filter.mp hi).1

theorem point_key_count : pointKeys.card = 2230 :=
  (List.toFinset_card_of_nodup point_keys_nodup).trans key_count

theorem weak_key_count : weakKeys.card = 505 :=
  (List.toFinset_card_of_nodup WeakInventory.inventory.2.1).trans WeakInventory.inventory.1

theorem intersection_count : (pointKeys ∩ weakKeys).card = 505 := by
  have h : pointKeys ∩ weakKeys = weakKeys := by
    apply Finset.ext
    intro k
    exact Finset.mem_inter.trans ⟨And.right, fun hk => ⟨weak_keys_subset hk,hk⟩⟩
  rw [h, weak_key_count]

theorem residual_count : residualKeys.card = 1725 := by
  unfold residualKeys
  rw [Finset.card_sdiff_of_subset weak_keys_subset, point_key_count, weak_key_count]

theorem mem_residual {k : Key} :
    k ∈ residualKeys ↔ k ∈ keys.toList ∧ k ∉ WeakInventory.keys := by
  simp only [residualKeys, pointKeys, weakKeys, Finset.mem_sdiff, List.mem_toFinset]

theorem permanent_of_weak {k : Key} (hk : k ∈ WeakInventory.keys) : PermanentKey k := by
  intro B signs
  exact WeakInventory.end_to_end B ⟨k,hk,Equiv.refl _,signs⟩

theorem required_of_residual (remaining : ResidualRequired) : Required := by
  intro j
  by_cases hw : representative j ∈ WeakInventory.keys
  · exact permanent_of_weak hw
  · have hj : representative j ∈ keys.toList :=
      Array.getElem_mem_toList (xs := keys) (i := j.val) (by rw [key_count]; exact j.isLt)
    exact remaining _ (mem_residual.mpr ⟨hj,hw⟩)

theorem required_iff_residual : Required ↔ ResidualRequired := by
  refine ⟨?_, required_of_residual⟩
  intro good k hk
  have h : k ∈ keys := Array.mem_toList_iff.mp (mem_residual.mp hk).1
  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp h
  exact good ⟨i,by rw [← key_count]; exact hi⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``point_keys_nodup, ``weak_keys_subset, ``point_key_count, ``weak_key_count,
      ``intersection_count, ``residual_count, ``mem_residual, ``permanent_of_weak,
      ``required_of_residual, ``required_iff_residual] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Points
