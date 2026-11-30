import Maths.SixSpeciesClassification.Triangular
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! A downstream logistic species driven by a persistent autonomous LV block. -/

namespace Maths.SixSpeciesClassification.Downstream
open Filter Topology Matrix
open scoped BigOperators Matrix
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The uniform logarithmic bound for a fixed linear combination of resident logs. -/
def logBound (w : ι → ℝ) (l u : ℝ) : ℝ :=
  ∑ i, |w i| * max |Real.log l| |Real.log u|

private theorem logBound_spec (w x : ι → ℝ) {l u : ℝ} (hl : 0 < l)
    (hx : ∀ i, l ≤ x i ∧ x i ≤ u) :
    |∑ i, w i * Real.log (x i)| ≤ logBound w l u := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have h₁ := Real.log_le_log hl (hx i).1
  have h₂ := Real.log_le_log (hl.trans_le (hx i).1) (hx i).2
  apply abs_le.mpr
  constructor
  · linarith [neg_abs_le (Real.log l), le_max_left |Real.log l| |Real.log u|]
  · exact h₂.trans ((le_abs_self _).trans (le_max_right _ _))

/-- With p the exponential of a weighted sum of resident log densities, v=p/y
satisfies a forced linear equation. Bounds on p give uniform bounds on y. -/
theorem ratio_bounds {p y : ℝ → ℝ} {b z L U : ℝ} (hb : 0 < b) (hz : 0 < z)
    (hL : 0 < L) (hU : 0 < U)
    (hp : ∀ᶠ t in atTop, L ≤ p t ∧ p t ≤ U)
    (hy : ∀ᶠ t in atTop, 0 < y t)
    (hd : ∀ᶠ t in atTop, HasDerivAt (fun s => p s / y s)
      (b * p t - (b * z) * (p t / y t)) t) :
    ∀ᶠ t in atTop, z * L / (2 * U) < y t ∧ y t < 2 * z * U / L := by
  let v := fun t => p t / y t
  have hup : ∀ᶠ t in atTop, v t < 2 * U / z := by
    apply linear_upper (a := b * z) (k := U / z) (d := fun t => b * p t - (b*z)*v t)
      (mul_pos hb hz) ((div_lt_div_iff_of_pos_right hz).mpr (by linarith))
    filter_upwards [hp, hd] with t hpt hdt
    refine ⟨hdt, ?_⟩
    have h := mul_le_mul_of_nonneg_left hpt.2 hb.le
    have he : z * (U / z) = U := mul_div_cancel₀ _ hz.ne'
    nlinarith
  have hlo : ∀ᶠ t in atTop, -v t < -(L / (2*z)) := by
    apply linear_upper (a := b * z) (k := -(L / z))
      (d := fun t => -(b * p t - (b*z)*v t)) (mul_pos hb hz)
    · apply neg_lt_neg
      apply div_lt_div_of_pos_left hL hz
      linarith
    filter_upwards [hp, hd] with t hpt hdt
    refine ⟨hdt.neg, ?_⟩
    have h := mul_le_mul_of_nonneg_left hpt.1 hb.le
    have he : z * (L / z) = L := mul_div_cancel₀ _ hz.ne'
    nlinarith
  filter_upwards [hp, hy, hup, hlo] with t hpt hyt hut hlt
  have hu := (lt_div_iff₀ hz).mp hut
  have hl := (div_lt_iff₀ (show 0 < 2 * z by positivity)).mp (neg_lt_neg_iff.mp hlt)
  dsimp [v] at hu hl
  field_simp [hyt.ne'] at hu hl
  constructor
  · apply (div_lt_iff₀ (show 0 < 2 * U by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hpt.1 hz.le]
  · apply (lt_div_iff₀ hL).mpr
    nlinarith [mul_le_mul_of_nonneg_left hpt.2 hz.le]

/-- The downstream species eventually lies in a fixed interior interval for
every positive solution whose autonomous resident coordinates eventually lie in
[l,u]. The interval depends only on the coefficients, equilibrium and resident
box. The variables are centred at the compatible equilibrium (z,a). -/
theorem downstream_bounds [DecidableEq ι] (A : Matrix ι ι ℝ) (c z : ι → ℝ) (b a l u : ℝ)
    (hA : A.det ≠ 0) (hb : 0 < b) (ha : 0 < a) (hl : 0 < l) :
    ∃ d m : ℝ, 0 < d ∧ 0 < m ∧ ∀ (x : ℝ → ι → ℝ) (y : ℝ → ℝ),
      (∀ᶠ t in atTop, ∀ i, l ≤ x t i ∧ x t i ≤ u) →
      (∀ᶠ t in atTop, 0 < y t) →
      (∀ᶠ t in atTop, ∀ i, HasDerivAt (fun s => x s i)
        (x t i * (A *ᵥ (x t - z)) i) t) →
      (∀ᶠ t in atTop, HasDerivAt y
        (y t * (c ⬝ᵥ (x t - z) + b * (a - y t))) t) →
      ∀ᶠ t in atTop, d < y t ∧ y t < m := by
  let w := c ᵥ* A⁻¹
  have hw : w ᵥ* A = c := by
    dsimp [w]
    rw [Matrix.vecMul_vecMul, A.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hA), Matrix.vecMul_one]
  let M := logBound w l u
  let L := Real.exp (-M)
  let U := Real.exp M
  have hL : 0 < L := Real.exp_pos _
  have hU : 0 < U := Real.exp_pos _
  refine ⟨a * L / (2*U), 2*a*U/L, by positivity, by positivity, ?_⟩
  intro x y hx hy hdx hdy
  let p := fun t => Real.exp (∑ i, w i * Real.log (x t i))
  apply ratio_bounds (p := p) hb ha hL hU _ hy
  · filter_upwards [hx, hy, hdx, hdy] with t hxt hyt hdxt hdyt
    have hsum : HasDerivAt (fun s => ∑ i, w i * Real.log (x s i))
        (w ⬝ᵥ (A *ᵥ (x t - z))) t := by
      apply HasDerivAt.fun_sum
      intro i _
      have hi := hl.trans_le (hxt i).1
      convert ((hdxt i).log hi.ne').const_mul (w i) using 1
      field_simp [hi.ne']
    rw [Matrix.dotProduct_mulVec, hw] at hsum
    convert hsum.exp.div hdyt hyt.ne' using 1
    dsimp [p]
    field_simp [hyt.ne']
    ring
  · filter_upwards [hx] with t hxt
    have h := abs_le.mp (logBound_spec w (x t) hl hxt)
    exact ⟨Real.exp_le_exp.mpr h.1, Real.exp_le_exp.mpr h.2⟩

end
end Maths.SixSpeciesClassification.Downstream
