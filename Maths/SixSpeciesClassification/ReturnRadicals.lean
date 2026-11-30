import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Exact inequalities for radical allocations and zero-growth formal faces. -/
namespace Maths.SixSpeciesClassification.ReturnRadicals

open Finset

/-- Each allocated monomial is bounded by a geometric mean. The aggregate
allocation stays within the two available polynomial budgets. -/
theorem radical_allocation {ι : Type*} (s : Finset ι) {f g r : ι → ℝ} {L R : ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i)
    (hr : ∀ i ∈ s, r i ^ 2 ≤ f i * g i)
    (hL : ∑ i ∈ s, f i ≤ L) (hR : ∑ i ∈ s, g i ≤ R) :
    ∑ i ∈ s, r i ≤ Real.sqrt (L * R) := by
  apply Real.le_sqrt_of_sq_le
  exact (sum_sq_le_sum_mul_sum_of_sq_le_mul s hf hg hr).trans
    (mul_le_mul hL hR (sum_nonneg hg) ((sum_nonneg hf).trans hL))

/-- Nonpositive rates with strictly positive occupation weights and zero
weighted mean vanish at each occupied vertex. -/
theorem weak_rates_vanish {ι : Type*} (s : Finset ι) {w f : ι → ℝ}
    (hw : ∀ i ∈ s, 0 < w i) (hf : ∀ i ∈ s, f i ≤ 0)
    (heq : ∑ i ∈ s, w i * f i = 0) :
    ∀ i ∈ s, f i = 0 := by
  have hsum : ∑ i ∈ s, -(w i * f i) = 0 := by
    rw [sum_neg_distrib, heq, neg_zero]
  have hn : ∀ i ∈ s, 0 ≤ -(w i * f i) := fun i hi =>
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hw i hi).le (hf i hi))
  intro i hi
  have hz := (sum_eq_zero_iff_of_nonneg hn).mp hsum i hi
  exact (mul_eq_zero.mp (neg_eq_zero.mp hz)).resolve_left (hw i hi).ne'

/-- If only one occupied vertex can contribute to a protected rate, that
vertex's rate vanishes even when its sign was initially unknown. -/
theorem sole_rate_vanishes {ι : Type*} (s : Finset ι) {w f : ι → ℝ} {i : ι}
    (hi : i ∈ s) (hw : 0 < w i) (hother : ∀ j ∈ s, j ≠ i → f j = 0)
    (heq : ∑ j ∈ s, w j * f j = 0) : f i = 0 := by
  classical
  rw [sum_eq_single_of_mem i hi (fun j hj hji => by rw [hother j hj hji, mul_zero])] at heq
  exact (mul_eq_zero.mp heq).resolve_left hw.ne'

/-- A point satisfying the plane equations for S and the extra zero rate
equations also satisfies the plane equations for T at its original densities. -/
theorem extend_plane_equations {ι : Type*} {S T : Set ι} {x g : ι → ℝ}
    (hST : S ⊆ T) (hx : ∀ i ∉ S, x i = 0) (hg : ∀ i ∈ S, g i = 0)
    (hnew : ∀ i ∈ T, i ∉ S → g i = 0) :
    (∀ i ∉ T, x i = 0) ∧ (∀ i ∈ T, g i = 0) := by
  refine ⟨fun i hi => hx i (fun h => hi (hST h)), ?_⟩
  intro i hi
  by_cases hs : i ∈ S
  · exact hg i hs
  · exact hnew i hi hs

end Maths.SixSpeciesClassification.ReturnRadicals
