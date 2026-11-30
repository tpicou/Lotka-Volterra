import Maths.SixSpeciesClassification.ProfileAFormalFaces
import Maths.SixSpeciesClassification.PrincipalExtension

/-! The formal face extension equation binds resident-population signs to
actual invasion-rate signs. Zero and unphysical formal populations remain
in the domain throughout. -/
namespace Maths.SixSpeciesClassification.ProfileAFaceExtension
open Matrix ProfileARealization PositiveEquilibriumNormalization ProfileAFormalFaces
noncomputable section

private def deleteEquiv (S : Face) (i : Fin 6) (hi : i ∈ S) :
    {j : S // j ≠ ⟨i,hi⟩} ≃ (S.erase i) where
  toFun j := ⟨j.val.val,Finset.mem_erase.mpr
    ⟨fun h => j.property (Subtype.ext h),j.val.property⟩⟩
  invFun j := ⟨⟨j.val,Finset.mem_of_mem_erase j.property⟩,
    fun h => (Finset.mem_erase.mp j.property).1 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Deletion inside a face subtype agrees with erasing that species from
the original finite support; determinant signs incur no permutation factor. -/
theorem deleted_face_determinant (B : Interaction) (S : Face)
    (i : Fin 6) (hi : i ∈ S) :
    ((faceMatrix B S).submatrix (fun j : {j : S // j ≠ ⟨i,hi⟩} => j.val)
      (fun j : {j : S // j ≠ ⟨i,hi⟩} => j.val)).det =
      (faceMatrix B (S.erase i)).det := by
  have he : (faceMatrix B S).submatrix
      (fun j : {j : S // j ≠ ⟨i,hi⟩} => j.val)
      (fun j : {j : S // j ≠ ⟨i,hi⟩} => j.val) =
      (faceMatrix B (S.erase i)).submatrix (deleteEquiv S i hi) (deleteEquiv S i hi) := by
    rfl
  rw [he,Matrix.det_submatrix_equiv_self]

/-- The resident coordinate on S equals its invasion residual on S\{i}
times a strictly positive determinant ratio. This undivided identity keeps
the original coefficient scales and requires no physicality. -/
theorem formalFace_erase_identity (B : Interaction) (r : State)
    (hB : RealizesCanonical B) (S : Face) (i : Fin 6) (hi : i ∈ S) :
    (faceMatrix B S).det * formalFace B r S i =
      (faceMatrix B (S.erase i)).det * formalRate B r (S.erase i) i := by
  have hy0 (j : Fin 6) (hj : j ∉ S) : formalFace B r (S.erase i) j = 0 :=
    formalFace_absent B r (S.erase i) j
      (fun h => hj (Finset.mem_of_mem_erase h))
  have hz : faceMatrix B S *ᵥ (fun j : S => formalFace B r S j) =
      fun j : S => r j := by
    simpa only [formalFace_present] using residentVector_equation B r hB S
  have hy (j : S) (hj : j ≠ ⟨i,hi⟩) :
      (faceMatrix B S *ᵥ (fun k : S => formalFace B r (S.erase i) k)) j = r j := by
    rw [faceMatrix_mulVec B S _ hy0]
    have hjmem : (j:Fin 6) ∈ S.erase i :=
      Finset.mem_erase.mpr ⟨fun h => hj (Subtype.ext h),j.property⟩
    have h := formalFace_resident B r hB (S.erase i) j hjmem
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
  rw [deleted_face_determinant,hres] at h
  exact h

theorem formalFace_erase_ratio (B : Interaction) (r : State)
    (hB : RealizesCanonical B) (S : Face) (i : Fin 6) (hi : i ∈ S) :
    formalFace B r S i =
      ((faceMatrix B (S.erase i)).det / (faceMatrix B S).det) *
        formalRate B r (S.erase i) i := by
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (faceMatrix_det_pos B hB S).ne').mpr
  nlinarith only [formalFace_erase_identity B r hB S i hi]

theorem formalFace_pos_iff_rate_pos (B : Interaction) (r : State)
    (hB : RealizesCanonical B) (S : Face) (i : Fin 6) (hi : i ∈ S) :
    0 < formalFace B r S i ↔ 0 < formalRate B r (S.erase i) i := by
  rw [formalFace_erase_ratio B r hB S i hi]
  exact mul_pos_iff_of_pos_left
    (div_pos (faceMatrix_det_pos B hB _) (faceMatrix_det_pos B hB _))

theorem formalFace_nonpos_iff_rate_nonpos (B : Interaction) (r : State)
    (hB : RealizesCanonical B) (S : Face) (i : Fin 6) (hi : i ∈ S) :
    formalFace B r S i ≤ 0 ↔ formalRate B r (S.erase i) i ≤ 0 := by
  simpa only [not_lt] using not_congr (formalFace_pos_iff_rate_pos B r hB S i hi)

theorem formalFace_zero_iff_rate_zero (B : Interaction) (r : State)
    (hB : RealizesCanonical B) (S : Face) (i : Fin 6) (hi : i ∈ S) :
    formalFace B r S i = 0 ↔ formalRate B r (S.erase i) i = 0 := by
  rw [formalFace_erase_ratio B r hB S i hi,mul_eq_zero]
  simp only [(div_pos (faceMatrix_det_pos B hB _) (faceMatrix_det_pos B hB _)).ne',
    false_or]

/-- Adding an absent species gives the original-coordinate Cramer identity
on all formal faces, including those which are not physical. -/
theorem formalFace_insert_identity (B : Interaction) (r : State)
    (hB : RealizesCanonical B) (S : Face) (i : Fin 6) (hi : i ∉ S) :
    (faceMatrix B (insert i S)).det * formalFace B r (insert i S) i =
      (faceMatrix B S).det * formalRate B r S i := by
  have h := formalFace_erase_identity B r hB (insert i S) i (by simp)
  have he : (insert i S).erase i = S := Finset.erase_insert hi
  rw [he] at h
  exact h

/-- Resident extension-rate flags characterize the physicality of the
unique formal face. No missing-species flag is assumed here. -/
theorem physical_formal_iff_rates (B : Interaction) (r : State)
    (hB : RealizesCanonical B) (mask : ℕ) :
    FacePhysical B r mask
      (formalFace B r (Finset.univ.filter (ProfileACanonical.present mask))) ↔
      ∀ i, ProfileACanonical.present mask i →
        0 < formalRate B r ((Finset.univ.filter (ProfileACanonical.present mask)).erase i) i := by
  constructor
  · intro hx i hi
    exact (formalFace_pos_iff_rate_pos B r hB _ i (by simpa)).mp (hx.positive i hi)
  · intro hr
    refine ⟨?_,?_,?_⟩
    · intro i hi
      exact formalFace_absent B r _ i (by simpa using hi)
    · intro i hi
      exact (formalFace_pos_iff_rate_pos B r hB _ i (by simpa)).mpr (hr i hi)
    · intro i hi
      exact formalFace_resident B r hB _ i (by simpa)

/-- The scanner's resident flags now express existence of an actual
physical face, rather than positivity of unrelated Boolean atoms. -/
theorem exists_physical_iff_rates (B : Interaction) (r : State)
    (hB : RealizesCanonical B) (mask : ℕ) :
    (∃ x, FacePhysical B r mask x) ↔
      ∀ i, ProfileACanonical.present mask i →
        0 < formalRate B r ((Finset.univ.filter (ProfileACanonical.present mask)).erase i) i := by
  constructor
  · rintro ⟨x,hx⟩
    have he := physical_eq_formal B r hB mask x hx
    rw [he] at hx
    exact (physical_formal_iff_rates B r hB mask).mp hx
  · intro h
    exact ⟨_,(physical_formal_iff_rates B r hB mask).mpr h⟩

end
end Maths.SixSpeciesClassification.ProfileAFaceExtension
