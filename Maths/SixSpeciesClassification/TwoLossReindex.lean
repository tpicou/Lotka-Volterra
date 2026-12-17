import Maths.SixSpeciesClassification.TwoLossDeletion
import Maths.SixSpeciesClassification.CondensedExpand

/-! Match the deleted gain coefficients to signed Laplace polynomials.
After a principal deletion the cofactor sign uses the positions in the
remaining five-element order. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.TwoLoss
open Matrix PrincipalGrowth
noncomputable section

theorem deleted_adjugate_succAbove {n : ℕ} (M : Square (n+1)) (j : Fin (n+1)) (i k : Fin n) :
    (deleted M j).adjugate ⟨j.succAbove i,j.succAbove_ne i⟩ ⟨j.succAbove k,j.succAbove_ne k⟩ =
      (M.submatrix j.succAbove j.succAbove).adjugate i k := by
  exact (congrArg (fun A : Square n => A i k)
    (Matrix.adjugate_submatrix_equiv_self (finSuccAboveEquiv j) (deleted M j))).symm

theorem ev_nonneg {x : Nat → ℝ} (hx : ∀ i, 0 ≤ x i) (p : Poly) : 0 ≤ ev x p := by
  apply List.sum_nonneg
  intro a ha
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp ha
  apply List.prod_nonneg
  intro y hy
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
  exact hx i

theorem deleted_upper (a b : Nat) {x : Nat → ℝ} (hx : ∀ i, 0 ≤ x i)
    (j : Fin 6) (i k : Fin 5) :
    (deleted (templateMatrix a b x) j).adjugate
      ⟨j.succAbove i,j.succAbove_ne i⟩ ⟨j.succAbove k,j.succAbove_ne k⟩ ≤
    ev x (Expansion.parts a b (j.succAbove ∘ k.succAbove) (j.succAbove ∘ i.succAbove)
      (decide ((k.val + i.val) % 2 = 0))) := by
  rw [deleted_adjugate_succAbove,Matrix.adjugate_fin_succ_eq_det_submatrix,
    Matrix.submatrix_submatrix,Expansion.parts_eq]
  simp only [neg_one_pow_eq_ite,Nat.even_iff]
  split
  · rename_i h
    simp only [h,decide_true,one_mul]
    exact sub_le_self _ (ev_nonneg hx _)
  · rename_i h
    simp only [h,decide_false,neg_one_mul,neg_sub]
    exact sub_le_self _ (ev_nonneg hx _)

/-- The diagonal-only monomial in a strict comparison survives even if
some of the prescribed off-diagonal entries vanish. -/
theorem positive_slots {a b : Nat} {x : Nat → ℝ} (hx : ∀ i, 0 ≤ x i)
    (principal : PrincipalPositive 6 (templateMatrix a b x))
    (t : Nat) (small : t < 36) (diag : t % 7 = 0) : 0 < x t := by
  let i : Fin 6 := ⟨t / 7, by omega⟩
  have slot : 6*i.val+i.val = t := by dsimp [i]; omega
  have pos := PrincipalRestriction.det_submatrix_pos (templateMatrix a b x) principal
    (fun _ : Fin 1 => i) (fun _ _ _ => Subsingleton.elim _ _)
  rw [Matrix.det_fin_one,Matrix.submatrix_apply] at pos
  rcases (hx t).eq_or_lt with zero | gt
  · simp [templateMatrix,slot,← zero] at pos
  · exact gt

def up (i : Fin 4) : Fin 6 := Fin.castLE (by decide : 4 ≤ 6) i

def ordinary (M : Square 6) (i j : Fin 4) : ℝ :=
  max (M⁻¹ (up i) (up j)) 0 / M⁻¹ (up i) (up i)

def beta (M : Square 6) : ℝ := deletedGain M 0 3 1 (by decide) (by decide)
def gamma (M : Square 6) : ℝ := deletedGain M 3 0 1 (by decide) (by decide)

theorem ordinary_bound {M : Square 6} (principal : PrincipalPositive 6 M)
    (i j : Fin 4) {d u : ℝ} (diagonal : M.adjugate (up i) (up i) = d)
    (entry : M.adjugate (up i) (up j) ≤ u) (hu : 0 ≤ u) : ordinary M i j ≤ u / d := by
  have pos := det_pos M principal
  have unit := isUnit_iff_ne_zero.mpr pos.ne'
  rw [adjugate_entry M unit] at entry diagonal
  rw [ordinary,← diagonal,← mul_div_mul_left _ _ pos.ne',mul_max_of_nonneg _ _ pos.le,mul_zero]
  exact div_le_div_of_nonneg_right (max_le entry hu) (mul_pos pos (diag_pos M principal _)).le

end
end Maths.SixSpeciesClassification.CondensedReturns.TwoLoss
