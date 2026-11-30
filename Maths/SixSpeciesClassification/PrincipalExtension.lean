import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-! Exact one-coordinate extension identities. These are polynomial identities;
they do not assume invertibility, physicality, or a nonzero residual. -/
namespace Maths.SixSpeciesClassification.PrincipalExtension
open Matrix
open scoped Matrix
noncomputable section

private theorem adjugate_diag_fin {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (i : Fin (n+1)) :
    A.adjugate i i = (A.submatrix i.succAbove i.succAbove).det := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  have hs : (-1:ℝ)^((i:ℕ)+i) = 1 := by
    rw [← two_mul, pow_mul]
    norm_num
  rw [hs, one_mul]

/-- A diagonal adjugate entry is the principal determinant after deleting
that coordinate, for any finite index type. -/
theorem adjugate_diag_subtype {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (i : I) :
    A.adjugate i i =
      (A.submatrix (fun j : {j : I // j ≠ i} => j.val)
        (fun j : {j : I // j ≠ i} => j.val)).det := by
  letI : Nonempty I := ⟨i⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let e : I ≃ Fin (n+1) := Fintype.equivFinOfCardEq hn
  let f : Fin n → {j : I // j ≠ i} := fun j =>
    ⟨e.symm ((e i).succAbove j), by
      intro he
      have hh := congrArg e he
      simp only [e.apply_symm_apply] at hh
      exact Fin.succAbove_ne (e i) j hh⟩
  have hf : Function.Bijective f := by
    constructor
    · intro j k h
      apply Fin.succAbove_right_injective (p := e i)
      have hh := congrArg (fun x : {j : I // j ≠ i} => e x.val) h
      simpa only [f,e.apply_symm_apply] using hh
    · intro x
      have hx : e x.val ≠ e i := fun h => x.property (e.injective h)
      obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hx
      refine ⟨j,Subtype.ext ?_⟩
      change e.symm ((e i).succAbove j) = x.val
      rw [hj,e.symm_apply_apply]
  let t : Fin n ≃ {j : I // j ≠ i} := Equiv.ofBijective f hf
  have he : (A.submatrix e.symm e.symm).submatrix
      (e i).succAbove (e i).succAbove =
      (A.submatrix (fun j : {j : I // j ≠ i} => j.val)
        (fun j : {j : I // j ≠ i} => j.val)).submatrix t t := by
    rfl
  have h := adjugate_diag_fin (A.submatrix e.symm e.symm) (e i)
  rw [Matrix.adjugate_submatrix_equiv_self,he,Matrix.det_submatrix_equiv_self] at h
  simpa only [Matrix.submatrix_apply,e.symm_apply_apply] using h

/-- If all but one residual vanish, the difference at that coordinate is
controlled by its principal cofactor. Valid even for singular matrices. -/
theorem residual_identity {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (b z y : I → ℝ) (i : I)
    (hz : A *ᵥ z = b) (hy : ∀ j, j ≠ i → (A *ᵥ y) j = b j) :
    A.det * (z i-y i) =
      (A.submatrix (fun j : {j : I // j ≠ i} => j.val)
        (fun j : {j : I // j ≠ i} => j.val)).det * (b i-(A *ᵥ y) i) := by
  have hr : A *ᵥ (z-y) = Pi.single i (b i-(A *ᵥ y) i) := by
    rw [Matrix.mulVec_sub,hz]
    ext j
    by_cases hj : j=i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne hj,hy j hj]
  have he := congrArg (fun v => A.adjugate *ᵥ v) hr
  rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,
    Matrix.one_mulVec,Matrix.mulVec_single] at he
  have h := congrFun he i
  change A.det * (z i-y i) = A.adjugate i i * (b i-(A *ᵥ y) i) at h
  rw [adjugate_diag_subtype] at h
  nlinarith only [h]

/-- Extending a solution with one zero coordinate gives an exact scalar
residual identity, without any sign or nonsingularity assumptions. -/
theorem extension_identity {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (b z y : I → ℝ) (i : I)
    (hz : A *ᵥ z = b) (hy : ∀ j, j ≠ i → (A *ᵥ y) j = b j)
    (hyi : y i=0) :
    A.det * z i =
      (A.submatrix (fun j : {j : I // j ≠ i} => j.val)
        (fun j : {j : I // j ≠ i} => j.val)).det * (b i-(A *ᵥ y) i) := by
  simpa only [hyi,sub_zero] using residual_identity A b z y i hz hy

end
end Maths.SixSpeciesClassification.PrincipalExtension
