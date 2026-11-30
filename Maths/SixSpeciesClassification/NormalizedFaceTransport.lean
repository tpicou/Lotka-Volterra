import Maths.SixSpeciesClassification.FamilyFacePlacement
import Maths.SixSpeciesClassification.PositiveEquilibriumNormalization

namespace Maths.SixSpeciesClassification.NormalizedFaceTransport
open Maths.Counterexample FamilyFaceGeometry ProfileAFormalFaces ProfileAUVWMixtures

noncomputable section
open PositiveEquilibriumNormalization (coordinates interaction speed)
open ProfileARowCertificates (maskFace)

/-- A normalized interaction matrix has the all-ones equilibrium. -/
structure Parameters where
  coeff : Interaction

instance : Family Parameters where
  matrix := Parameters.coeff
  Good := fun p => PrincipalGrowth.PrincipalPositive 6 (-p.coeff)
  principal := fun _ h => h

def normalized (B : Interaction) (q : State) : Parameters := ⟨interaction B q⟩

variable {B : Interaction} {r q : State}
  (hd : ∀ i, B i i < 0) (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0)
  (hP : PrincipalGrowth.PrincipalPositive 6 (-B)) (hn : Good (normalized B q))

include hd hq heq in
theorem growth (x : State) (i : Fin 6) :
    perCapita B r x i = speed B q i * perCapita (matrix (normalized B q))
      (intrinsic (normalized B q)) (coordinates q x) i := by
  rw [← PositiveEquilibriumNormalization.growth_fin_six,
    PositiveEquilibriumNormalization.growth_normalization B r q x hd hq heq,
    PositiveEquilibriumNormalization.normalized_growth_affine]
  rfl

include hd hq heq hP hn
theorem formal (s : Mask) :
    coordinates q (formalFace B r (cell s)) =
      formalFace (matrix (normalized B q)) (intrinsic (normalized B q)) (cell s) := by
  apply formalFace_unique_of_principal _ _ hn
  · intro i hi
    exact (PositiveEquilibriumNormalization.coordinates_zero_iff _ _ hq _).mpr (formalFace_absent _ _ _ i hi)
  · intro i hi
    have z := formalFace_resident_of_principal B r hP _ i hi
    change perCapita B r _ i = 0 at z
    rw [growth hd hq heq _ i] at z
    exact (mul_eq_zero.mp z).resolve_left (PositiveEquilibriumNormalization.speed_positive B q hd hq i).ne'

theorem rate_scale (s : Mask) (i : Fin 6) :
    formalRate B r (cell s) i = speed B q i * rate (normalized B q) s i := by
  change perCapita B r _ _ = _
  rw [growth hd hq heq,formal hd hq heq hP hn]
  exact congrArg _ (rate_eq (normalized B q) hn s i)

theorem transport : FamilyFacePlacement.Transport B r (normalized B q) := by
  have signs (s : Mask) (i : Fin 6) :
      (0 < formalRate B r (cell s) i ↔ 0 < rate (normalized B q) s i) ∧
      (formalRate B r (cell s) i < 0 ↔ rate (normalized B q) s i < 0) := by
    rw [rate_scale hd hq heq hP hn]
    have hs := PositiveEquilibriumNormalization.speed_positive B q hd hq i
    simp [hs,mul_neg_iff,not_lt_of_ge hs.le]
  have missing (s : Mask) (i : Fin 6) (hi : resident s i = false) :
      (0 < formalRate B r (cell s) i ↔ 0 < coordAt (normalized B q) s i) ∧
      (formalRate B r (cell s) i < 0 ↔ coordAt (normalized B q) s i < 0) := by
    simpa [rate,hi] using signs s i
  refine ⟨?_,missing,?_,?_⟩
  · intro s phys i hi
    have eq := congrFun (formal hd hq heq hP hn s) i
    have pop := population_eq (normalized B q) hn s i
    simp only [hi,ite_true] at pop
    rw [← pop]
    change 0 < formalFace _ _ (cell s) i
    rw [← eq]
    exact (PositiveEquilibriumNormalization.coordinates_positive_iff _ _ hq _).mpr (phys _ ((cell_mem ..).mpr hi))
  · intro s i loss
    have h := (signs s i).2.mp loss
    cases hs : resident s i <;> simp_all [rate]
  · rintro s t ⟨ne,gained,lost⟩
    refine ⟨fun eq => ne (eq ▸ rfl),?_,?_⟩
    · intro i ht hs
      have pos := gained _ ((cell_mem ..).mpr ht) (fun h => by simpa [hs] using (cell_mem _ _).mp h)
      exact le_of_not_gt (fun l => pos.not_gt ((missing s i hs).2.mpr l))
    · intro i hs ht
      have neg := lost _ ((cell_mem ..).mpr hs) (fun h => by simpa [ht] using (cell_mem _ _).mp h)
      exact le_of_not_gt (fun g => neg.not_gt ((missing t i ht).1.mpr g))

end

end Maths.SixSpeciesClassification.NormalizedFaceTransport
