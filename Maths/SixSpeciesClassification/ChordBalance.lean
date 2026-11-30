import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar inequalities for balanced weights in a reciprocal tree with one chord. -/

namespace Maths.SixSpeciesClassification.ChordBalance

/-- Completing the square in the first coordinate clears its denominator. -/
theorem square_left (a b c x y : ℝ) :
    4 * a * (a * x ^ 2 + b * y ^ 2 - c * x * y) =
      (2 * a * x - c * y) ^ 2 + (4 * a * b - c ^ 2) * y ^ 2 := by
  ring

/-- Completing the square in the second coordinate gives the other pivot. -/
theorem square_right (a b c x y : ℝ) :
    4 * b * (a * x ^ 2 + b * y ^ 2 - c * x * y) =
      (2 * b * y - c * x) ^ 2 + (4 * a * b - c ^ 2) * x ^ 2 := by
  ring

/-- A positive determinant makes the quadratic form strictly positive away from the origin.
The chord coefficient may have either sign. -/
theorem quadratic_pos {a b c x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hdet : c ^ 2 < 4 * a * b) (hxy : (x, y) ≠ (0, 0)) :
    0 < a * x ^ 2 + b * y ^ 2 - c * x * y := by
  by_cases hx : x = 0
  · have hy : y ≠ 0 := fun hy => hxy (Prod.ext hx hy)
    have hs : 0 < (4 * a * b - c ^ 2) * y ^ 2 :=
      mul_pos (sub_pos.mpr hdet) (sq_pos_of_ne_zero hy)
    have pos := add_pos_of_nonneg_of_pos (sq_nonneg (2 * a * x - c * y)) hs
    rw [← square_left] at pos
    exact (mul_pos_iff_of_pos_left (mul_pos (by norm_num) ha)).mp pos
  · have hs : 0 < (4 * a * b - c ^ 2) * x ^ 2 :=
      mul_pos (sub_pos.mpr hdet) (sq_pos_of_ne_zero hx)
    have h := add_pos_of_nonneg_of_pos (sq_nonneg (2 * b * y - c * x)) hs
    rw [← square_right] at h
    exact (mul_pos_iff_of_pos_left (mul_pos (by norm_num) hb)).mp h

/-- The gap from the maximum of the adjacent-edge expression is one square. -/
theorem adjacent_square {h : ℝ} (hh : 0 < h) (s : ℝ) :
    1 + 1 / h - (s - (s - 1) ^ 2 * h / 4) =
      h / 4 * (s - (1 + 2 / h)) ^ 2 := by
  field_simp [ne_of_gt hh]
  ring

/-- The maximizing weight exceeds one and gives strict slack below the threshold. -/
theorem adjacent_cut {h γ : ℝ} (hh : 0 < h) (hγ : γ < 1 + 1 / h) :
    let s := 1 + 2 / h
    1 < s ∧ γ + (s - 1) ^ 2 * h / 4 < s := by
  dsimp only
  refine ⟨lt_add_of_pos_right 1 (div_pos (by norm_num) hh), ?_⟩
  have heq := adjacent_square hh (1 + 2 / h)
  rw [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero] at heq
  linarith


/-- The cut weight equalizing a normalized tree entry to the prescribed
positive magnitude also exceeds the elementary quadratic lower bound. -/
theorem equalizing_cut {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    let s := (Real.sqrt (h + t ^ 2) + t) ^ 2 / h
    1 < s ∧ h * (s - 1) ^ 2 = 4 * s * t ^ 2 ∧ 1 + 4 * t ^ 2 / h < s := by
  let u := Real.sqrt (h + t ^ 2)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hsq : u ^ 2 = h + t ^ 2 := Real.sq_sqrt (add_nonneg hh.le (sq_nonneg t))
  have hut : t < u := by
    by_contra! hle
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (add_nonneg ht.le hu)]
  have hlower : 1 + 4 * t ^ 2 / h < (u + t) ^ 2 / h := by
    apply (lt_div_iff₀ hh).mpr
    calc
      (1 + 4 * t ^ 2 / h) * h = h + 4 * t ^ 2 := by field_simp
      _ < (u + t) ^ 2 := by nlinarith [mul_pos ht (sub_pos.mpr hut)]
  have hgap : 0 < 4 * t ^ 2 / h := div_pos (mul_pos (by norm_num) (sq_pos_of_pos ht)) hh
  refine ⟨(lt_add_of_pos_right 1 hgap).trans hlower, ?_, hlower⟩
  change h * ((u + t) ^ 2 / h - 1) ^ 2 = 4 * ((u + t) ^ 2 / h) * t ^ 2
  have hd : (u + t) ^ 2 / h - 1 = 2 * t * (u + t) / h := by
    field_simp [hh.ne']
    nlinarith
  rw [hd]
  field_simp [hh.ne']
  ring

end Maths.SixSpeciesClassification.ChordBalance
