import Mathlib.Tactic

set_option autoImplicit false

namespace Maths.SixSpeciesClassification.ProfileAWTerminalComparison

structure Parameters where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  g : ℝ
  h : ℝ
  i : ℝ
  j : ℝ
  k : ℝ
  l : ℝ
  w : ℝ

structure Positive (p : Parameters) : Prop where
  a : 0 < p.a
  b : 0 < p.b
  c : 0 < p.c
  d : 0 < p.d
  e : 0 < p.e
  f : 0 < p.f
  g : 0 < p.g
  h : 0 < p.h
  i : 0 < p.i
  j : 0 < p.j
  k : 0 < p.k
  l : 0 < p.l
  w : 0 ≤ p.w

abbrev State := Fin 6 → ℝ

/-- The literal normalized w-family, with both optional positive inputs zero. -/
def growth (p : Parameters) (x : State) : State := ![
  1 - p.a + p.b - p.c - x 0 + p.a * x 1 - p.b * x 4 + p.c * x 5,
  1 + p.d - p.e - p.d * x 0 - x 1 + p.e * x 2,
  1 + p.f - p.g - x 2 - p.f * x 3 + p.g * x 5,
  1 - p.h - p.i + p.h * x 2 - x 3 + p.i * x 4,
  1 - p.j + p.j * x 0 - x 4,
  1 + p.k + p.l + p.w - p.k * x 0 - p.l * x 3 - p.w * x 4 - x 5]

namespace Parameters

def H (p : Parameters) : ℝ := 1 + p.f * p.h + p.g * p.h * p.l
def P (p : Parameters) : ℝ := 1 + p.a * p.d
def A (p : Parameters) : ℝ :=
  p.P * p.H + p.k * (p.c * (1 + p.f * p.h) + p.a * p.e * p.g)
def B (p : Parameters) : ℝ :=
  p.b * p.H + p.c * (1 + p.f * p.h) * p.w + p.c * p.l * p.i +
  p.a * p.e * p.i * (p.f + p.g * p.l) + p.a * p.e * p.g * p.w

end Parameters

open Parameters

theorem coefficients_positive (p : Parameters) (hp : Positive p) :
    0 < p.H ∧ 0 < p.P ∧ 0 < p.A ∧ 0 < p.B := by
  rcases hp with ⟨ha, hb, hc, hd, he, hf, hg, hh, hi, hj, hk, hl, hw⟩
  dsimp [H, P, A, B]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity

/-- Actual resident equations, with species four absent, determine these
three population differences. No feasibility or missing-rate guard is used. -/
theorem resident_differences (p : Parameters) (x : State)
    (h4 : x 4 = 0) (h2 : growth p x 2 = 0)
    (h3 : growth p x 3 = 0) (h5 : growth p x 5 = 0) :
    p.H * (x 2 - 1) = p.i * (p.f + p.g * p.l) + p.g * (p.k * (1 - x 0) + p.w) ∧
    p.H * (x 3 - 1) = p.h * p.g * (p.k * (1 - x 0) + p.w) - p.i ∧
    p.H * (x 5 - 1) = (1 + p.f * p.h) * (p.k * (1 - x 0) + p.w) + p.l * p.i := by
  simp only [growth, Matrix.cons_val, h4, mul_zero] at h2 h3 h5
  dsimp [H]
  constructor
  · linear_combination -h2 - p.g * h5 + (p.f + p.g * p.l) * h3
  constructor
  · linear_combination -p.h * h2 - h3 - p.h * p.g * h5
  · linear_combination p.l * p.h * h2 + p.l * h3 - (1 + p.f * p.h) * h5

/-- The row-zero residual is retained in the exact terminal comparison. -/
theorem comparison_identity (p : Parameters) (x : State)
    (h4 : x 4 = 0) (h2 : growth p x 2 = 0)
    (h3 : growth p x 3 = 0) (h5 : growth p x 5 = 0) :
    p.a * p.H * (p.j - 1) * growth p x 1 -
      (p.A + p.B) * (-growth p x 4) =
      (p.A + p.j * p.B) * x 0 - p.H * (p.j - 1) * growth p x 0 := by
  obtain ⟨hx2, _, hx5⟩ := resident_differences p x h4 h2 h3 h5
  simp only [growth, Matrix.cons_val, h4, mul_zero]
  dsimp [A, B, P, H] at *
  linear_combination (p.j - 1) * (p.a * p.e * hx2 + p.c * hx5)

/-- The comparison applies to any actual terminal population satisfying the
three resident equations and the two stated nonpositive missing-row guards.
It is not a whole-mixture exclusion or a class permanence result. -/
theorem terminal_comparison (p : Parameters) (hp : Positive p) (x : State)
    (h4 : x 4 = 0) (h2 : growth p x 2 = 0)
    (h3 : growth p x 3 = 0) (h5 : growth p x 5 = 0)
    (hx0 : 0 ≤ x 0) (hg0 : growth p x 0 ≤ 0) (hg4 : growth p x 4 < 0) :
    1 < p.j ∧ 0 < growth p x 1 ∧
      (p.A + p.B) * (-growth p x 4) ≤ p.a * p.H * (p.j - 1) * growth p x 1 := by
  obtain ⟨hH, _, hA, hB⟩ := coefficients_positive p hp
  have ha := hp.a
  have hjpos := hp.j
  have hrow4 : growth p x 4 = 1 - p.j + p.j * x 0 := by
    simp [growth, h4]
  have hj : 1 < p.j := by
    have hprod := mul_nonneg (le_of_lt hp.j) hx0
    rw [hrow4] at hg4
    linarith
  have hidentity := comparison_identity p x h4 h2 h3 h5
  have hnonneg : 0 ≤ (p.A + p.j * p.B) * x 0 - p.H * (p.j - 1) * growth p x 0 := by
    have hleft : 0 ≤ (p.A + p.j * p.B) * x 0 := by positivity
    have hright : p.H * (p.j - 1) * growth p x 0 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hg0
    linarith
  have hbound : (p.A + p.B) * (-growth p x 4) ≤ p.a * p.H * (p.j - 1) * growth p x 1 := by
    linarith
  have hleftpos : 0 < (p.A + p.B) * (-growth p x 4) :=
    mul_pos (add_pos hA hB) (neg_pos.mpr hg4)
  have hfactor : 0 < p.a * p.H * (p.j - 1) := by positivity
  have hGC : 0 < growth p x 1 := by
    by_contra hn
    have hmul : p.a * p.H * (p.j - 1) * growth p x 1 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hfactor) (le_of_not_gt hn)
    linarith
  exact ⟨hj, hGC, hbound⟩

theorem terminal_comparison_strict (p : Parameters) (hp : Positive p) (x : State)
    (h4 : x 4 = 0) (h2 : growth p x 2 = 0)
    (h3 : growth p x 3 = 0) (h5 : growth p x 5 = 0)
    (hx0 : 0 ≤ x 0) (hg0 : growth p x 0 ≤ 0) (hg4 : growth p x 4 < 0)
    (hstrict : 0 < x 0 ∨ growth p x 0 < 0) :
    (p.A + p.B) * (-growth p x 4) < p.a * p.H * (p.j - 1) * growth p x 1 := by
  obtain ⟨hH, _, hA, hB⟩ := coefficients_positive p hp
  have hjpos := hp.j
  obtain ⟨hj, _, _⟩ := terminal_comparison p hp x h4 h2 h3 h5 hx0 hg0 hg4
  have hid := comparison_identity p x h4 h2 h3 h5
  have hleft : 0 ≤ (p.A + p.j * p.B) * x 0 := by positivity
  have hright : p.H * (p.j - 1) * growth p x 0 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hg0
  rcases hstrict with hstrict | hstrict
  · have hleftpos : 0 < (p.A + p.j * p.B) * x 0 := by positivity
    linarith
  · have hrightneg : p.H * (p.j - 1) * growth p x 0 < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hstrict
    linarith

end Maths.SixSpeciesClassification.ProfileAWTerminalComparison
