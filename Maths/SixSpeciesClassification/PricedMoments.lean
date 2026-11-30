import Maths.SixSpeciesClassification.SizeBiased

/-! Affine growth prices on the ordinary and resident-weighted means of an optimal mixture. -/
namespace Maths.SixSpeciesClassification.PricedMoments

open Maths.SixSpeciesClassification.Covariance Maths.SixSpeciesClassification.SizeBiased

noncomputable section

variable {S I J : Type*} [Fintype S] [Fintype I] [Fintype J]

/-- An affine price that is constant at all positive-mass support points
takes the same value at their population barycenter. The coefficients `a`
and intercepts `r` are already multiplied by the row prices. -/
theorem score_at_mean (w : S → ℝ) (x : J → S → ℝ) (a : I → J → ℝ)
    (r : I → ℝ) (β : ℝ) (hw : ∑ s, w s = 1)
    (h : ∀ s, w s ≠ 0 → (∑ i, (r i + ∑ j, a i j * x j s)) = β) :
    (∑ i, (r i + ∑ j, a i j * mean w (x j))) = β := by
  simp_rw [← mean_affine w x _ _ hw]
  simp only [mean]
  rw [Finset.sum_comm]
  calc
    _ = ∑ s, w s * β := by
      apply Finset.sum_congr rfl
      intro s _
      rw [← Finset.mul_sum]
      by_cases hs : w s = 0
      · simp [hs]
      · rw [h s hs]
    _ = β := by rw [← Finset.sum_mul, hw, one_mul]

/-- Reweighting the same supports by a resident's normalized abundance
preserves the exposed price. The resulting barycenter is a column of second moments. -/
theorem score_at_resident_mean (w f : S → ℝ) (x : J → S → ℝ) (a : I → J → ℝ)
    (r : I → ℝ) (β : ℝ) (hf : mean w f = 1)
    (h : ∀ s, w s ≠ 0 → (∑ i, (r i + ∑ j, a i j * x j s)) = β) :
    (∑ i, (r i + ∑ j, a i j * second w f (x j))) = β := by
  let v := fun s => w s * f s
  have hv : ∑ s, v s = 1 := hf
  have hx (j : J) : mean v (x j) = second w f (x j) := (biased_basis w f _ hf).2
  have hh (s : S) (hs : v s ≠ 0) := h s (left_ne_zero_of_mul hs)
  simpa only [hx] using score_at_mean v x a r β hv hh

/-- At the full equilibrium, the input from a species to itself in the
mean-normalized chart recovers its exposing row price. -/
theorem full_diagonal_input (p d : ℝ) (hd : 0 < d) :
    (p * d) * (1 / d) = p := by
  rw [one_div, mul_assoc, mul_inv_cancel₀ hd.ne', mul_one]

/-- A positive interaction magnitude preserves comparisons of scaled
abundances, for any real coefficients on the two sides. -/
theorem input_ratio_comparison (c a b x y : ℝ) (hc : 0 < c) :
    a * (c * x) < b * (c * y) ↔ a * x < b * y := by
  rw [mul_left_comm a c x, mul_left_comm b c y, mul_lt_mul_iff_right₀ hc]

/-- The same comparison holds between a sum of inputs and a doubled
reference abundance. -/
theorem input_midpoint_comparison (c x y z : ℝ) (hc : 0 < c) :
    c * x + c * y < 2 * (c * z) ↔ x + y < 2 * z := by
  rw [← mul_add, mul_left_comm (2 : ℝ) c z]
  exact mul_lt_mul_iff_right₀ hc

end
end Maths.SixSpeciesClassification.PricedMoments
