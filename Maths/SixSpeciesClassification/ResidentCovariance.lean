import Maths.SixSpeciesClassification.CondensedReturnMixture

/-! Centered face populations and growth rates, under one saturated occupation
law. These are covariances of conditional means across supports. No claim is
made about within-support fluctuations of the original orbit. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.ResidentCovariance
open Maths.Counterexample ProfileAFormalFaces
open ProfileAUVWMixtures (Mask resident)
open FamilyFaceGeometry (cell)
noncomputable section

def pop (σ : Equiv.Perm (Fin 6)) (B : Interaction) (r : State) (i : Fin 6) (s : Mask) : ℝ :=
  formalFace B r (cell ((encode σ).symm s)) (σ i)

def rate (σ : Equiv.Perm (Fin 6)) (B : Interaction) (r : State) (i : Fin 6) (s : Mask) : ℝ :=
  formalRate B r (cell ((encode σ).symm s)) (σ i)

variable {σ : Equiv.Perm (Fin 6)} {B : Interaction} {r : State} (v : WeightedFaces σ B r)

def mean (x : Mask → ℝ) : ℝ := ∑ s, v.w s * x s

def center (x : Mask → ℝ) (s : Mask) : ℝ := x s - mean v x

/-- An unnormalized tilt of the centered observable by the first coordinate. -/
def cov (x y : Mask → ℝ) : ℝ := ∑ s, v.w s * x s * center v y s

theorem mean_center (x : Mask → ℝ) : mean v (center v x) = 0 := by
  simp only [center, mean, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    v.mass, one_mul, sub_self]

theorem center_as_diff (x : Mask → ℝ) (s : Mask) :
    center v x s = ∑ t, v.w t * (x s - x t) := by
  simp only [center, mean, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, v.mass, one_mul]

theorem center_rate (i : Fin 6) (s : Mask) :
    center v (rate σ B r i) s = ∑ j, B (σ i) (σ j) * center v (pop σ B r j) s := by
  have affine (t : Mask) :
      rate σ B r i t = r (σ i) + ∑ j, B (σ i) (σ j) * pop σ B r j t :=
    congrArg (fun z : ℝ => r (σ i) + z) (Equiv.sum_comp σ
      (fun j => B (σ i) j * formalFace B r (cell ((encode σ).symm t)) j)).symm
  have diff (t : Mask) : rate σ B r i s - rate σ B r i t =
      ∑ j, B (σ i) (σ j) * (pop σ B r j s - pop σ B r j t) := by
    simp only [affine, mul_sub, Finset.sum_sub_distrib, add_sub_add_left_eq_sub]
  rw [center_as_diff]
  simp only [diff, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [center_as_diff, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => mul_left_comm ..

/-- In particular, choose x to be the population of any resident species. -/
theorem cov_rate (x : Mask → ℝ) (i : Fin 6) :
    cov v x (rate σ B r i) = ∑ j, B (σ i) (σ j) * cov v x (pop σ B r j) := by
  simp only [cov, center_rate, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => mul_left_comm ..

theorem cov_eq (x y : Mask → ℝ) :
    cov v x y = mean v (fun s => x s * y s) - mean v x * mean v y := by
  simp only [cov, mean, center, mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul]

theorem cov_symm (x y : Mask → ℝ) : cov v x y = cov v y x := by
  rw [cov_eq, cov_eq]
  simp only [mul_comm]

theorem cov_centered (x y : Mask → ℝ) :
    cov v x y = ∑ s, v.w s * center v x s * center v y s := by
  calc
    _ = cov v x y - mean v x * mean v (center v y) := by rw [mean_center, mul_zero, sub_zero]
    _ = _ := by
      unfold cov mean
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      unfold center mean
      ring

theorem variance (x : Mask → ℝ) :
    0 ≤ cov v x x ∧ (cov v x x = 0 ↔ ∀ s, 0 < v.w s → center v x s = 0) := by
  rw [cov_centered]
  have nn (s : Mask) (_ : s ∈ Finset.univ) :
      0 ≤ v.w s * center v x s * center v x s := by
    rw [mul_assoc]
    exact mul_nonneg (v.nonneg s) (mul_self_nonneg _)
  refine ⟨Finset.sum_nonneg nn, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg nn]
  constructor
  · intro h s hs
    have z := h s (Finset.mem_univ s)
    rw [mul_assoc] at z
    exact (mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_left hs.ne')).elim id id
  · intro h s _
    rcases (v.nonneg s).eq_or_lt with z | hs
    · rw [← z, zero_mul, zero_mul]
    simp only [h s hs, mul_zero]

theorem absent (s : Mask) (i : Fin 6) (h : resident s i = false) : pop σ B r i s = 0 :=
  formalFace_absent _ _ _ _ (fun a =>
    Bool.false_ne_true (h.symm.trans ((mem_display σ s i).mp a)))

def occupied (i : Fin 6) : Prop := ∃ s, 0 < v.w s ∧ resident s i = true

theorem mean_pop_pos (i : Fin 6) (occ : occupied v i) : 0 < mean v (pop σ B r i) := by
  obtain ⟨s, hs, hx⟩ := occ
  refine Finset.sum_pos' ?_ ⟨s, Finset.mem_univ _, mul_pos hs
    (v.physical s hs _ ((mem_display σ s i).mpr hx))⟩
  intro t _
  rcases (v.nonneg t).eq_or_lt with z | ht
  · simp only [← z, zero_mul, le_refl]
  cases h : resident t i with
  | false => simp only [absent t i h, mul_zero, le_refl]
  | true => exact (mul_pos ht (v.physical t ht _ ((mem_display σ t i).mpr h))).le

theorem cov_vanish (i : Fin 6) (ho : ¬ occupied v i) (y : Mask → ℝ) :
    cov v (pop σ B r i) y = 0 := by
  apply Finset.sum_eq_zero
  intro s _
  rcases (v.nonneg s).eq_or_lt with z | hs
  · rw [← z, zero_mul, zero_mul]
  cases h : resident s i with
  | false => rw [absent s i h, mul_zero, zero_mul]
  | true => exact (ho ⟨s, hs, h⟩).elim

private theorem cov_of_zero_product (i : Fin 6) (y : Mask → ℝ)
    (h : ∀ s, 0 < v.w s → resident s i = true → y s = 0) :
    cov v (pop σ B r i) y = mean v (pop σ B r i) * (-mean v y) := by
  rw [cov_eq, mul_neg]
  have hz : mean v (fun s => pop σ B r i s * y s) = 0 := by
    apply Finset.sum_eq_zero
    intro s _
    change v.w s * (pop σ B r i s * y s) = 0
    rcases (v.nonneg s).eq_or_lt with z | hs
    · rw [← z, zero_mul]
    cases hi : resident s i with
    | false => rw [absent s i hi, zero_mul, mul_zero]
    | true => rw [h s hs hi, mul_zero, mul_zero]
  rw [hz, zero_sub]

theorem disjoint_cov (i j : Fin 6) (hi : occupied v i) (hj : occupied v j)
    (disj : ∀ s, 0 < v.w s → resident s i = true → resident s j = false) :
    cov v (pop σ B r i) (pop σ B r j) < 0 := by
  rw [cov_of_zero_product v i (pop σ B r j) (fun s hs h => absent s j (disj s hs h))]
  exact mul_neg_of_pos_of_neg (mean_pop_pos v i hi) (neg_neg_of_pos (mean_pop_pos v j hj))

theorem cov_diag (i : Fin 6) :
    cov v (pop σ B r i) (rate σ B r i) = mean v (pop σ B r i) * (-mixtureRate σ B r v.w i) :=
  cov_of_zero_product v i (rate σ B r i) (fun s hs h => v.resident_zero s hs i h)

theorem cov_diag_sign (i : Fin 6) (hi : occupied v i) :
    0 ≤ cov v (pop σ B r i) (rate σ B r i) ∧
    (0 < cov v (pop σ B r i) (rate σ B r i) ↔ mixtureRate σ B r v.w i < 0) ∧
    (cov v (pop σ B r i) (rate σ B r i) = 0 ↔ mixtureRate σ B r v.w i = 0) := by
  have hx := mean_pop_pos v i hi
  rw [cov_diag]
  refine ⟨mul_nonneg hx.le (neg_nonneg.mpr (v.saturated i)), ?_, ?_⟩
  · rw [mul_pos_iff_of_pos_left hx, neg_pos]
  · simp only [mul_eq_zero, hx.ne', false_or, neg_eq_zero]

end
end Maths.SixSpeciesClassification.CondensedReturns.ResidentCovariance
