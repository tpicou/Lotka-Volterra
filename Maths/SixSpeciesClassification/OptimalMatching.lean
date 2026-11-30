import Maths.SixSpeciesClassification.ChordBalance
import Mathlib.Tactic.LinearCombination

/-! Sharp scalar optimization for internal edges in the tree-cut matching test. -/
namespace Maths.SixSpeciesClassification.OptimalMatching

noncomputable def internalLimit (h : ℝ) : ℝ := (Real.sqrt (h + 1) + 1)^2 / h

/-- The largest admissible internal cut is strictly larger than the
previous elementary choice; at its endpoint the two-coordinate determinant vanishes. -/
theorem internal_limit {h : ℝ} (hh : 0 < h) :
    1 < internalLimit h ∧ h * (internalLimit h - 1)^2 = 4 * internalLimit h ∧
      1 + 4 / h < internalLimit h := by
  simpa [internalLimit] using ChordBalance.equalizing_cut hh (by norm_num : (0:ℝ) < 1)

/-- The determinant gap factors into the distance from the sharp endpoint
and a strictly positive factor on the allowed half-line. -/
theorem internal_factor {h S : ℝ} (heq : h * (S-1)^2 = 4*S) (s : ℝ) :
    (S-1) * (4*s - h*(s-1)^2) = (S-s) * (4+h*(s-1)*(S-1)) := by
  linear_combination -(s-1)*heq

/-- No better factor is possible for an isolated internal two-coordinate block. -/
theorem internal_cut_iff {h s : ℝ} (hh : 0 < h) (hs : 1 ≤ s) :
    h*(s-1)^2 < 4*s ↔ s < internalLimit h := by
  obtain ⟨hS,heq,_⟩ := internal_limit hh
  have hfac : 0 < 4+h*(s-1)*(internalLimit h-1) := by positivity
  have hid := internal_factor heq s
  constructor
  · intro hcut
    have hp : 0 < (internalLimit h-s)*(4+h*(s-1)*(internalLimit h-1)) := by
      rw [← hid]
      exact mul_pos (sub_pos.mpr hS) (sub_pos.mpr hcut)
    exact sub_pos.mp ((mul_pos_iff_of_pos_right hfac).mp hp)
  · intro hcut
    have hp : 0 < (internalLimit h-1)*(4*s-h*(s-1)^2) := by
      rw [hid]
      exact mul_pos (sub_pos.mpr hcut) hfac
    exact sub_pos.mp ((mul_pos_iff_of_pos_left (sub_pos.mpr hS)).mp hp)

/-- Every factor below the sharp endpoint is attained by a strict internal
cut, so finite products of these endpoint factors are valid strict thresholds. -/
theorem exists_internal_weight {h γ : ℝ} (hh : 0 < h) (hγ : γ < internalLimit h) :
    ∃ s : ℝ, 1 < s ∧ γ < s ∧ h*(s-1)^2 < 4*s := by
  have hS := (internal_limit hh).1
  have hm : max 1 γ < internalLimit h := max_lt hS hγ
  let s := (max 1 γ + internalLimit h)/2
  have hs : max 1 γ < s := by dsimp [s]; linarith
  have hsS : s < internalLimit h := by dsimp [s]; linarith
  have hs1 : 1 < s := lt_of_le_of_lt (le_max_left _ _) hs
  exact ⟨s,hs1,lt_of_le_of_lt (le_max_right _ _) hs,
    (internal_cut_iff hh hs1.le).mpr hsS⟩

/-- A rational internal cut useful for the four-coordinate example. -/
theorem unit_internal_five : (1:ℝ)*(5-1)^2 < 4*5 := by norm_num

/-- A rational four-coordinate example: the optimized internal cut gives
a sum of four squares. The earlier elementary matching bound does not cover it. -/
theorem example_squares (x y z w : ℝ) :
    x*(x+1000*y+4000*w) + 1000*y*(y-x+z) +
      5000*z*(z-y+1000*w) + 5000000*w*(w-z) =
    (x+2000*w)^2 + 1000000*w^2 + 1000*(y-2*z)^2 + 1000*z^2 := by ring

/-- Strict positivity of the example's weighted population-displacement form. -/
theorem example_strict {x y z w : ℝ} (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0) :
    0 < x*(x+1000*y+4000*w) + 1000*y*(y-x+z) +
      5000*z*(z-y+1000*w) + 5000000*w*(w-z) := by
  rw [example_squares]
  by_cases hw : w = 0
  · by_cases hz : z = 0
    · simp only [hw,hz,mul_zero,add_zero,sub_zero,zero_pow (by decide : 2 ≠ 0)]
      rcases hne with hx | hy | hz' | hw'
      · nlinarith [sq_pos_of_ne_zero hx,sq_nonneg y]
      · nlinarith [sq_nonneg x,sq_pos_of_ne_zero hy]
      · exact (hz' hz).elim
      · exact (hw' hw).elim
    · nlinarith [sq_nonneg (x+2000*w),sq_nonneg w,sq_nonneg (y-2*z),sq_pos_of_ne_zero hz]
  · nlinarith [sq_nonneg (x+2000*w),sq_pos_of_ne_zero hw,sq_nonneg (y-2*z),sq_nonneg z]

end Maths.SixSpeciesClassification.OptimalMatching
