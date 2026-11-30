import Maths.SixSpeciesClassification.Averaged4ePrincipal
import Maths.SixSpeciesClassification.FamilyFaceGeometry

namespace Maths.SixSpeciesClassification.Averaged4eGeometry
open BulkAveraged4e ProfileAUVWMixtures ProfileAFormalFaces ProfileAUVWBasis
open ProfileAUVWGeometry (erase erase_resident present_iff keep_eq)
open ProfileARowCertificates (maskFace)
noncomputable section
instance : FamilyFaceGeometry.Family Parameters :=
  ⟨BulkAveraged4e.matrix,Positive,Averaged4ePrincipal.displayed_principal⟩

export FamilyFaceGeometry (coordAt physical rate sign_erase rate_eq population_eq full_physical nested_gain cell cell_apply cell_mem)

open Maths.Counterexample (Interaction perCapita)
open Averaged4eRealization (RealizesWith params normalized_representation
  diagonal_negative original_growth)

theorem normalized_formal {o : Fin 8} {B : Interaction} (hB : RealizesWith o B) (r q : State)
    (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0) (s : Mask) :
    PositiveEquilibriumNormalization.coordinates q (formalFace B r (cell s)) =
      formalFace (matrix (params B q)) (intrinsic (params B q)) (cell s) := by
  have hP := Averaged4ePrincipal.displayed_principal _ (normalized_representation hB q hq).1
  apply formalFace_unique_of_principal _ _ hP
  · intro i hi
    exact (PositiveEquilibriumNormalization.coordinates_zero_iff _ _ hq _).mpr (formalFace_absent _ _ _ i hi)
  · intro i hi
    have z := formalFace_resident_of_principal B r (Averaged4ePrincipal.original_principal hB) _ i hi
    change perCapita B r _ i = 0 at z
    rw [original_growth hB r q _ hq heq i] at z
    exact (growth_eq_perCapita _ _ i).symm.trans
      ((mul_eq_zero.mp z).resolve_left
        (PositiveEquilibriumNormalization.speed_positive B q (diagonal_negative hB) hq i).ne')

theorem normalized_formalRate {o : Fin 8} {B : Interaction} (hB : RealizesWith o B) (r q : State)
    (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0) (s : Mask) (i : Fin 6) :
    formalRate B r (cell s) i = PositiveEquilibriumNormalization.speed B q i *
      formalRate (matrix (params B q)) (intrinsic (params B q)) (cell s) i := by
  change perCapita B r _ _ = _
  rw [original_growth hB r q _ hq heq i,normalized_formal hB r q hq heq s]
  exact congrArg _ (growth_eq_perCapita _ _ i)

variable {o : Fin 8} {B : Interaction} (hB : RealizesWith o B) (r q : State)
  (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0)
include hB hq heq
theorem physical_cell (s : Mask)
    (hp : ∀ i ∈ cell s, 0 < formalFace B r (cell s) i) : physical (params B q) s := by
  intro i hi
  have eq := congrFun (normalized_formal hB r q hq heq s) i
  have pop := population_eq (params B q) (normalized_representation hB q hq).1 s i
  simp only [hi,ite_true] at pop
  rw [← pop]
  change 0 < formalFace (matrix (params B q)) (intrinsic (params B q)) (cell s) i
  rw [← eq]
  apply (PositiveEquilibriumNormalization.coordinates_positive_iff _ _ hq _).mpr
  exact hp _ ((cell_mem ..).mpr hi)

theorem original_physical (s : Mask)
    (hp : ProfileACompensationRules.Physical B r s.val) : physical (params B q) s := by
  apply physical_cell hB r q hq heq
  exact hp

theorem growth_signs (s : Mask) (i : Fin 6) :
    (0 < formalRate B r (cell s) i ↔ 0 < rate (params B q) s i) ∧
    (formalRate B r (cell s) i < 0 ↔ rate (params B q) s i < 0) := by
  rw [normalized_formalRate hB r q hq heq s i,cell_apply,show formalRate (matrix (params B q)) (intrinsic (params B q)) (maskFace s.val) i = rate (params B q) s i from rate_eq (params B q) (normalized_representation hB q hq).1 s i]
  have hs := PositiveEquilibriumNormalization.speed_positive B q (diagonal_negative hB) hq i
  simp [hs,mul_neg_iff,not_lt_of_ge hs.le]

theorem missing_signs (s : Mask) (i : Fin 6) (absent : resident s i = false) :
    (0 < formalRate B r (cell s) i ↔ 0 < coordAt (params B q) s i) ∧
    (formalRate B r (cell s) i < 0 ↔ coordAt (params B q) s i < 0) := by
  simpa [rate,absent] using growth_signs hB r q hq heq s i

theorem negative_missing (s : Mask) (i : Fin 6)
    (loss : formalRate B r (cell s) i < 0) :
    resident s i = false ∧ coordAt (params B q) s i < 0 := by
  have h := (growth_signs hB r q hq heq s i).2.mp loss
  cases hs : resident s i <;> simp_all [rate]

theorem transport_edge (s t : Mask)
    (e : ProfileAProperGraphCommon.WeakEdge B r s.val t.val) :
    s ≠ t ∧
    (∀ i, resident t i = true → resident s i = false → 0 ≤ coordAt (params B q) s i) ∧
    (∀ i, resident s i = true → resident t i = false → coordAt (params B q) t i ≤ 0) := by
  obtain ⟨ne,gained,lost⟩ := e
  refine ⟨fun eq => ne (eq ▸ rfl),?_,?_⟩
  · intro i ht hs
    have positive := gained _ ((cell_mem ..).mpr ht) (fun h => by simpa [hs] using (cell_mem _ _).mp h)
    change 0 ≤ formalRate B r (maskFace s.val) _ at positive
    exact le_of_not_gt (fun loss => positive.not_gt ((missing_signs hB r q hq heq s i hs).2.mpr loss))
  · intro i hs ht
    have negative := lost _ ((cell_mem ..).mpr hs) (fun h => by simpa [ht] using (cell_mem _ _).mp h)
    change formalRate B r (maskFace t.val) _ ≤ 0 at negative
    exact le_of_not_gt (fun gain => negative.not_gt ((missing_signs hB r q hq heq t i ht).1.mpr gain))

end

end Maths.SixSpeciesClassification.Averaged4eGeometry
