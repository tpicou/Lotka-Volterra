import Maths.SixSpeciesClassification.Covariance
import Maths.SixSpeciesClassification.PrincipalGrowth

/-! A P-matrix excludes a saturated occupation law with nonzero rank-one covariance. -/
namespace Maths.SixSpeciesClassification.RankOneOccupation

open Matrix Covariance PrincipalGrowth
open scoped Matrix
noncomputable section

/-- The factorization is stated explicitly. The matrix sign conclusion derives from the
positive principal minors, and the occupied points obey resident complementarity. -/
theorem rank_one_excluded {n : ℕ} {K : Type*} [Fintype K] (A : Square n)
    (hA : PrincipalPositive n (-A)) (r : Fin n → ℝ)
    (w : K → ℝ) (x : Fin n → K → ℝ) (hw : ∑ s, w s = 1)
    (hp : ∀ s, 0 ≤ w s) (hx : ∀ i s, 0 ≤ x i s)
    (resident : ∀ i s, x i s * (r i + ∑ j, A i j * x j s) = 0)
    (d : Fin n → ℝ) (hd : d ≠ 0) (c : ℝ) (hc : 0 < c)
    (factor : ∀ i j, cov w (x i) (x j) = c * d i * d j)
    (saturated : ∀ i, mean w (fun s => r i + ∑ j, A i j * x j s) ≤ 0) : False := by
  obtain ⟨i, hi⟩ := sign_of_nonzero (-A) hA d hd
  have neg : d i * (∑ j, A i j * d j) < 0 := by
    simpa [Matrix.mulVec, dotProduct, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib,
      mul_neg] using hi
  have pos : 0 ≤ ∑ j, A i j * cov w (x i) (x j) := by
    rw [growth_balance w (x i) x (A i) (r i) hw (resident i)]
    exact mul_nonneg_of_nonpos_of_nonpos
      (neg_nonpos.mpr (Finset.sum_nonneg (fun s _ => mul_nonneg (hp s) (hx i s)))) (saturated i)
  have identity : (∑ j, A i j * cov w (x i) (x j)) = c * (d i * ∑ j, A i j * d j) := by
    simp_rw [factor]
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [identity] at pos
  exact (not_lt_of_ge pos) (mul_neg_of_pos_of_neg hc neg)

/-- In particular, no strictly positive mixture of two distinct feasible equilibria is
saturated. The affine Lotka–Volterra growth vectors at both input points are explicit. -/
theorem two_point_excluded {n : ℕ} (A : Square n) (hA : PrincipalPositive n (-A))
    (r y z : Fin n → ℝ) (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, 0 ≤ z i) (hne : y ≠ z)
    (ey : ∀ i, y i * (r i + ∑ j, A i j * y j) = 0)
    (ez : ∀ i, z i * (r i + ∑ j, A i j * z j) = 0)
    (p : ℝ) (hp : 0 < p) (hq : p < 1)
    (saturated : ∀ i, p * (r i + ∑ j, A i j * y j) +
      (1-p) * (r i + ∑ j, A i j * z j) ≤ 0) : False := by
  let w : Bool → ℝ := fun s => if s then p else 1-p
  let x (i : Fin n) (s : Bool) : ℝ := if s then y i else z i
  have norm : ∑ s, w s = 1 := by simp [w]
  have diff : (fun i => y i-z i) ≠ 0 := by
    intro e
    apply hne
    funext i
    exact sub_eq_zero.mp (congrFun e i)
  apply rank_one_excluded A hA r w x norm
    (fun s => by cases s <;> simp [w, hp.le, hq.le])
    (fun i s => by cases s <;> simp [x, hy i, hz i])
    (fun i s => by cases s <;> simp [x, ey i, ez i])
    (fun i => y i-z i) diff (p*(1-p)) (mul_pos hp (sub_pos.mpr hq))
  · intro i j
    simp [cov, mean, w, x]
    ring
  · intro i
    simpa [mean, w, x, Fintype.sum_bool, add_comm] using saturated i

end
end Maths.SixSpeciesClassification.RankOneOccupation
