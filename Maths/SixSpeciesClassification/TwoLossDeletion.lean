import Maths.SixSpeciesClassification.CondensedRingProduct

/-! The coefficient of a two-source comparison is obtained from the
principal matrix after deleting the other source. Both signed ratios
have the same positive denominator. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.TwoLoss
open Matrix
noncomputable section

section General
variable {I : Type*} [Fintype I] [DecidableEq I]

def deleted (M : Matrix I I ℝ) (j : I) : Matrix {t // t ≠ j} {t // t ≠ j} ℝ :=
  M.submatrix Subtype.val Subtype.val

/-- A bordered two-by-two minor of the inverse gives a cofactor of the
deletion. The diagonal inverse entry at j must be nonzero. -/
theorem deleted_adjugate (M : Matrix I I ℝ) (unit : IsUnit M.det) (j : I)
    (hj : M⁻¹ j j ≠ 0) (i k : {t // t ≠ j}) :
    (deleted M j).adjugate i k =
      M.det * (M⁻¹ j j * M⁻¹ i.val k.val - M⁻¹ i.val j * M⁻¹ j k.val) := by
  let T : Matrix {t // t ≠ j} {t // t ≠ j} ℝ := Matrix.of fun a b =>
    M⁻¹ j j * M⁻¹ a.val b.val - M⁻¹ a.val j * M⁻¹ j b.val
  have prod : deleted M j * T = M⁻¹ j j • (1 : Matrix {t // t ≠ j} {t // t ≠ j} ℝ) := by
    ext a b
    let f (t : I) := M a.val t * (M⁻¹ j j * M⁻¹ t b.val - M⁻¹ t j * M⁻¹ j b.val)
    have drop : (∑ t : {t // t ≠ j}, f t.val) = ∑ t, f t := by
      refine Fintype.sum_of_injective (fun t : {t // t ≠ j} => t.val) Subtype.val_injective
        _ _ ?_ (fun _ => rfl)
      intro t ht
      have eq : t = j := by
        by_contra ne
        exact ht ⟨⟨t,ne⟩,rfl⟩
      subst t
      simp [f]
    rw [Matrix.mul_apply]
    change (∑ t : {t // t ≠ j}, f t.val) = _
    rw [drop]
    calc
      _ = M⁻¹ j j * (M * M⁻¹) a.val b.val - (M * M⁻¹) a.val j * M⁻¹ j b.val := by
        rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro t _
        unfold f
        ring
      _ = _ := by
        simp [Matrix.mul_nonsing_inv M unit,Matrix.one_apply,Subtype.ext_iff,a.property]
  have det : (deleted M j).det = M.det * M⁻¹ j j :=
    (PrincipalExtension.adjugate_diag_subtype M j).symm.trans (adjugate_entry M unit j j)
  have adj := congrArg (fun A => (deleted M j).adjugate * A) prod
  rw [← Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_smul,Matrix.mul_one,det] at adj
  have h := congrArg (fun A => A i k) adj
  change (M.det * M⁻¹ j j) * T i k = M⁻¹ j j * (deleted M j).adjugate i k at h
  apply mul_left_cancel₀ hj
  rw [← h]
  change (M.det * M⁻¹ j j) * T i k = M⁻¹ j j * (M.det * T i k)
  ring

theorem deletePair_swap (M : Matrix I I ℝ) (unit : IsUnit M.det) {i j : I} (ne : i ≠ j) :
    deletePair M j i = deletePair M i j := by
  rw [← inverse_pair_det M unit ne.symm,← inverse_pair_det M unit ne]
  ring

end General

variable {n : ℕ} (M : PrincipalGrowth.Square n) (principal : PrincipalGrowth.PrincipalPositive n M)

include principal in
theorem det_pos : 0 < M.det :=
  PrincipalRestriction.det_submatrix_pos M principal id Function.injective_id

include principal in
theorem diag_pos (i : Fin n) : 0 < M⁻¹ i i := by
  have hd : 0 < M.adjugate i i := by
    rw [PrincipalExtension.adjugate_diag_subtype]
    exact PrincipalRestriction.det_submatrix_pos M principal _ Subtype.val_injective
  have pos := det_pos M principal
  rw [adjugate_entry M (isUnit_iff_ne_zero.mpr pos.ne')] at hd
  exact pos_of_mul_pos_right hd pos.le

include principal in
theorem deletePair_pos (i j : Fin n) : 0 < deletePair M i j :=
  PrincipalRestriction.det_submatrix_pos M principal
    (fun k : {k // ¬ (k = i ∨ k = j)} => k.val) Subtype.val_injective

include principal in
theorem inverse_pair_pos {i j : Fin n} (ne : i ≠ j) :
    0 < M⁻¹ i i * M⁻¹ j j - M⁻¹ i j * M⁻¹ j i := by
  have pos := det_pos M principal
  apply pos_of_mul_pos_left _ pos.le
  rw [inverse_pair_det M (isUnit_iff_ne_zero.mpr pos.ne') ne]
  exact deletePair_pos M principal i j

include principal in
theorem deleted_diagonal (i j : Fin n) (ij : i ≠ j) :
    (deleted M j).adjugate ⟨i,ij⟩ ⟨i,ij⟩ = deletePair M i j := by
  have unit := isUnit_iff_ne_zero.mpr (det_pos M principal).ne'
  rw [deleted_adjugate M unit j (diag_pos M principal j).ne',← inverse_pair_det M unit ij]
  ring

include principal in
/-- Signed coefficient on the third column after solving both source
equalities. The deleted coordinate is j and the surviving source is i. -/
theorem deleted_ratio (i j k : Fin n) (ij : i ≠ j) (kj : k ≠ j) :
    (M⁻¹ j j * M⁻¹ i k - M⁻¹ i j * M⁻¹ j k) /
      (M⁻¹ i i * M⁻¹ j j - M⁻¹ i j * M⁻¹ j i) =
    (deleted M j).adjugate ⟨i,ij⟩ ⟨k,kj⟩ / deletePair M i j := by
  have pos := det_pos M principal
  have unit := isUnit_iff_ne_zero.mpr pos.ne'
  rw [deleted_adjugate M unit j (diag_pos M principal j).ne',← inverse_pair_det M unit ij,
    mul_comm _ M.det,mul_div_mul_left _ _ pos.ne']

def deletedGain (i j k : Fin n) (ij : i ≠ j) (kj : k ≠ j) : ℝ :=
  max ((deleted M j).adjugate ⟨i,ij⟩ ⟨k,kj⟩) 0 / deletePair M i j

include principal in
theorem deletedGain_nonneg (i j k : Fin n) (ij : i ≠ j) (kj : k ≠ j) :
    0 ≤ deletedGain M i j k ij kj :=
  div_nonneg (le_max_right _ _) (deletePair_pos M principal i j).le

include principal in
theorem ratio_le_deletedGain (i j k : Fin n) (ij : i ≠ j) (kj : k ≠ j) :
    (M⁻¹ j j * M⁻¹ i k - M⁻¹ i j * M⁻¹ j k) /
      (M⁻¹ i i * M⁻¹ j j - M⁻¹ i j * M⁻¹ j i) ≤ deletedGain M i j k ij kj := by
  rw [deleted_ratio M principal i j k ij kj]
  exact div_le_div_of_nonneg_right (le_max_left _ _) (deletePair_pos M principal i j).le

end
end Maths.SixSpeciesClassification.CondensedReturns.TwoLoss
