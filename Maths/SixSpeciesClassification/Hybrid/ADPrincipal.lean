import Maths.SixSpeciesClassification.ProfileAFaceExtension
import Maths.SixSpeciesClassification.Hybrid.Joint60Faces

/-! The formal face extension identity only needs positive principal minors.
The sign comparison holds at masks of zero occupation and in any labeling. -/
namespace Maths.SixSpeciesClassification.Hybrid.AD.Principal
open Matrix ProfileARealization PositiveEquilibriumNormalization ProfileAFormalFaces
open CondensedReturns (encode mem_display positive)
open FamilyFaceGeometry (cell)
open ProfileAUVWMixtures (Mask resident)
noncomputable section
set_option maxHeartbeats 4000000

theorem formalFace_erase_identity_of_principal (B : Interaction) (r : State)
    (hB : PrincipalGrowth.PrincipalPositive 6 (-B)) (S : Face) (i : Fin 6) (hi : i ∈ S) :
    (faceMatrix B S).det * formalFace B r S i =
      (faceMatrix B (S.erase i)).det * formalRate B r (S.erase i) i := by
  have hy0 (j : Fin 6) (hj : j ∉ S) : formalFace B r (S.erase i) j = 0 :=
    formalFace_absent B r (S.erase i) j
      (fun h => hj (Finset.mem_of_mem_erase h))
  have hz : faceMatrix B S *ᵥ (fun j : S => formalFace B r S j) =
      fun j : S => r j := by
    simpa only [formalFace_present] using residentVector_equation_of_principal B r hB S
  have hy (j : S) (hj : j ≠ ⟨i,hi⟩) :
      (faceMatrix B S *ᵥ (fun k : S => formalFace B r (S.erase i) k)) j = r j := by
    rw [faceMatrix_mulVec B S _ hy0]
    have hjmem : (j:Fin 6) ∈ S.erase i :=
      Finset.mem_erase.mpr ⟨fun h => hj (Subtype.ext h),j.property⟩
    have h := formalFace_resident_of_principal B r hB (S.erase i) j hjmem
    dsimp [growth] at h
    linarith
  have hres : r i -
      (faceMatrix B S *ᵥ (fun j : S => formalFace B r (S.erase i) j)) ⟨i,hi⟩ =
      formalRate B r (S.erase i) i := by
    rw [faceMatrix_mulVec B S _ hy0]
    simp [formalRate,growth]
  have h := PrincipalExtension.extension_identity (faceMatrix B S)
    (fun j : S => r j) (fun j : S => formalFace B r S j)
    (fun j : S => formalFace B r (S.erase i) j) ⟨i,hi⟩ hz hy
    (formalFace_absent B r (S.erase i) i (by simp))
  rw [ProfileAFaceExtension.deleted_face_determinant,hres] at h
  exact h

theorem formalFace_erase_ratio_of_principal (B : Interaction) (r : State)
    (hB : PrincipalGrowth.PrincipalPositive 6 (-B)) (S : Face) (i : Fin 6) (hi : i ∈ S) :
    formalFace B r S i =
      ((faceMatrix B (S.erase i)).det / (faceMatrix B S).det) *
        formalRate B r (S.erase i) i := by
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (faceMatrix_det_pos_of_principal B hB S).ne').mpr
  nlinarith only [formalFace_erase_identity_of_principal B r hB S i hi]

theorem formalFace_pos_iff_rate_pos_of_principal (B : Interaction) (r : State)
    (hB : PrincipalGrowth.PrincipalPositive 6 (-B)) (S : Face) (i : Fin 6) (hi : i ∈ S) :
    0 < formalFace B r S i ↔ 0 < formalRate B r (S.erase i) i := by
  rw [formalFace_erase_ratio_of_principal B r hB S i hi]
  exact mul_pos_iff_of_pos_left
    (div_pos (faceMatrix_det_pos_of_principal B hB _) (faceMatrix_det_pos_of_principal B hB _))

/-- A deletion in catalogue labels transports to a single erasure
of the corresponding original species. -/
theorem erase_display (σ : Equiv.Perm (Fin 6)) (s t : Mask) (i : Fin 6)
    (del : ∀ j, resident t j = (resident s j && decide (j ≠ i))) :
    cell ((encode σ).symm t) = (cell ((encode σ).symm s)).erase (σ i) := by
  ext k
  obtain ⟨j, rfl⟩ := σ.surjective k
  rw [Finset.mem_erase, mem_display, mem_display, del]
  simp [and_comm]

theorem population_pos_iff (B : Interaction) (r : State)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (σ : Equiv.Perm (Fin 6)) (s t : Mask) (i : Fin 6) (hi : resident s i = true)
    (del : ∀ j, resident t j = (resident s j && decide (j ≠ i))) :
    0 < Joint60Faces.population σ B r s i ↔ positive σ B r t i := by
  unfold positive
  rw [erase_display σ s t i del]
  exact formalFace_pos_iff_rate_pos_of_principal B r principal _ _
    ((mem_display σ s i).mpr hi)

open Lean Elab Command in
run_cmd do
  for decl in #[``formalFace_erase_identity_of_principal, ``formalFace_erase_ratio_of_principal,
      ``formalFace_pos_iff_rate_pos_of_principal, ``erase_display, ``population_pos_iff] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.AD.Principal
