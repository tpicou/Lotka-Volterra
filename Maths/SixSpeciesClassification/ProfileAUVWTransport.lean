import Maths.SixSpeciesClassification.ProfileAUVWGeometry
import Maths.SixSpeciesClassification.ProfileAUVWCoverage

/-! Transport the normalized geometric tests through the species permutation
and the positive equilibrium change of coordinates. -/
namespace Maths.SixSpeciesClassification.ProfileAUVWTransport
open Maths.Counterexample ProfileAUVWMixtures ProfileAUVWRealization
open ProfileAUVWBoundary ProfileAUVWLocalization ProfileAUVWGeometry ProfileAFormalFaces
open ProfileARowCertificates (maskFace)
noncomputable section

def original (k : Relative) : Mask ≃ Mask :=
  (cell k).trans (Equiv.ofBijective (fun s : Mask => maskFace s.val)
    ⟨ProfileAStateSupport.maskFace_injective,ProfileAStateSupport.maskFace_surjective⟩).symm

theorem mask_original (k : Relative) (s : Mask) : maskFace (original k s).val = cell k s := by
  apply Equiv.apply_symm_apply (Equiv.ofBijective (fun s : Mask => maskFace s.val)
    ⟨ProfileAStateSupport.maskFace_injective,ProfileAStateSupport.maskFace_surjective⟩)

theorem original_mem (k : Relative) (s : Mask) (i : Fin 6) :
    permutation k i ∈ maskFace (original k s).val ↔ resident s i = true := by
  rw [mask_original,cell_mem]

@[simp] theorem original_full (k : Relative) : original k 63 = 63 := by
  apply ProfileAStateSupport.maskFace_injective
  change maskFace (original k 63).val = maskFace 63
  rw [mask_original,show maskFace 63 = Finset.univ by decide]
  ext i
  obtain ⟨j,rfl⟩ := (permutation k).surjective i
  simp only [cell_mem,Finset.mem_univ,iff_true]
  revert j; decide

@[simp] theorem original_zero (k : Relative) : original k 0 = 0 := by
  apply ProfileAStateSupport.maskFace_injective
  change maskFace (original k 0).val = maskFace 0
  rw [mask_original,show maskFace 0 = ∅ by decide]
  ext i
  obtain ⟨j,rfl⟩ := (permutation k).surjective i
  simp only [cell_mem,Finset.notMem_empty,iff_false]
  revert j; decide

theorem proper_iff (k : Relative) (s : Mask) : (original k s).val < 63 ↔ s.val < 63 := by
  have h : original k s = 63 ↔ s = 63 := by simpa only [original_full] using (original k).apply_eq_iff_eq (x := s) (y := 63)
  have b (u : Mask) : u.val < 63 ↔ u ≠ 63 := by revert u; decide
  simp only [b,ne_eq,h]

theorem subset_iff (k : Relative) (s t : Mask) :
    cell k s ⊆ cell k t ↔ maskFace s.val ⊆ maskFace t.val := by
  constructor
  · intro sub i hi
    exact (present_iff ..).mpr ((cell_mem ..).mp (sub ((cell_mem ..).mpr ((present_iff ..).mp hi))))
  · intro sub i hi
    obtain ⟨j,rfl⟩ := (permutation k).surjective i
    exact (cell_mem ..).mpr ((present_iff ..).mp (sub ((present_iff ..).mpr ((cell_mem ..).mp hi))))

abbrev params (k : Relative) (B : Interaction) (q : State) := extract (normalizedDisplay k B q)

variable {k : Relative} {B : Interaction} (hB : Realizes k B) (r q : State)
  (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0)
include hB hq heq

theorem physical_cell (s : Mask)
    (hp : ∀ i ∈ cell k s, 0 < formalFace B r (cell k s) i) : physical (params k B q) s := by
  intro i hi
  have eq := congrFun (normalized_formal hB r q hq heq s) i
  have pop := population_eq _ (normalized_representation hB q hq).1 s i
  simp only [hi,ite_true] at pop
  rw [← pop,← eq]
  apply (PositiveEquilibriumNormalization.coordinates_positive_iff _ _ hq _).mpr
  exact hp _ ((cell_mem ..).mpr hi)

theorem original_physical (s : Mask)
    (hp : ProfileACompensationRules.Physical B r (original k s).val) : physical (params k B q) s := by
  apply physical_cell hB r q hq heq
  simpa only [ProfileACompensationRules.Physical,mask_original] using hp

theorem growth_signs (s : Mask) (i : Fin 6) :
    (0 < formalRate B r (cell k s) (permutation k i) ↔ 0 < rate (params k B q) s i) ∧
    (formalRate B r (cell k s) (permutation k i) < 0 ↔ rate (params k B q) s i < 0) := by
  rw [normalized_formalRate hB r q hq heq s i,rate_eq _ (normalized_representation hB q hq).1]
  have hs := PositiveEquilibriumNormalization.speed_positive B q (diagonal_negative hB) hq (permutation k i)
  simp [hs,mul_neg_iff,not_lt_of_ge hs.le]

theorem missing_signs (s : Mask) (i : Fin 6) (absent : resident s i = false) :
    (0 < formalRate B r (cell k s) (permutation k i) ↔ 0 < coordAt (params k B q) s i) ∧
    (formalRate B r (cell k s) (permutation k i) < 0 ↔ coordAt (params k B q) s i < 0) := by
  simpa [rate,absent] using growth_signs hB r q hq heq s i

theorem negative_missing (s : Mask) (i : Fin 6)
    (loss : formalRate B r (cell k s) (permutation k i) < 0) :
    resident s i = false ∧ coordAt (params k B q) s i < 0 := by
  have h := (growth_signs hB r q hq heq s i).2.mp loss
  cases hs : resident s i <;> simp_all [rate]

theorem transport_edge (s t : Mask)
    (e : ProfileAProperGraphCommon.WeakEdge B r (original k s).val (original k t).val) :
    s ≠ t ∧
    (∀ i, resident t i = true → resident s i = false → 0 ≤ coordAt (params k B q) s i) ∧
    (∀ i, resident s i = true → resident t i = false → coordAt (params k B q) t i ≤ 0) := by
  obtain ⟨ne,gained,lost⟩ := e
  rw [mask_original,mask_original] at gained lost
  refine ⟨fun eq => ne (eq ▸ rfl),?_,?_⟩
  · intro i ht hs
    have positive := gained _ ((cell_mem ..).mpr ht) (by simp [cell_mem,hs])
    change 0 ≤ formalRate B r (maskFace (original k s).val) _ at positive
    rw [mask_original] at positive
    exact le_of_not_gt (fun loss => positive.not_gt ((missing_signs hB r q hq heq s i hs).2.mpr loss))
  · intro i hs ht
    have negative := lost _ ((cell_mem ..).mpr hs) (by simp [cell_mem,ht])
    change formalRate B r (maskFace (original k t).val) _ ≤ 0 at negative
    rw [mask_original] at negative
    exact le_of_not_gt (fun gain => negative.not_gt ((missing_signs hB r q hq heq t i ht).1.mpr gain))

end
end Maths.SixSpeciesClassification.ProfileAUVWTransport
