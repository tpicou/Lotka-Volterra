import Mathlib.Analysis.Calculus.Deriv.Inv
import Maths.SixSpeciesClassification.TerminalTrap
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Necessary conditions for representing one extra species as an affine
function of the abundances in a lower-dimensional Lotka–Volterra system. -/
namespace Maths.SixSpeciesClassification.AffineLift

/-- The constant, linear and pure-square coefficients of the tangency identity
force negative growth of a nonconstant affine coordinate with nonzero intercept
at every strictly positive point, if the reduced diagonal is negative. -/
theorem negative_at_positive_point {ι : Type*} [Fintype ι] (b a : ℝ)
    (c s l d y : ι → ℝ) (hb : b ≠ 0) (hc : ∃ i, c i ≠ 0)
    (hconst : b*a = 0) (hlinear : ∀ i, b*l i + a*c i = c i*s i)
    (hsquare : ∀ i, c i*d i = c i*l i)
    (hd : ∀ i, d i < 0) (hy : ∀ i, 0 < y i) :
    a + ∑ i, l i * y i < 0 := by
  have ha : a = 0 := (mul_eq_zero.mp hconst).resolve_left hb
  have hzero (i : ι) (hi : c i = 0) : l i = 0 := by
    have := hlinear i
    rw [hi, mul_zero, zero_mul, add_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hb
  have hactive (i : ι) (hi : c i ≠ 0) : l i < 0 :=
    (mul_left_cancel₀ hi (hsquare i)).symm ▸ hd i
  rw [ha, zero_add]
  obtain ⟨i, hi⟩ := hc
  apply Finset.sum_neg' (fun j _ => ?_) ⟨i, Finset.mem_univ _, mul_neg_of_neg_of_pos (hactive i hi) (hy i)⟩
  by_cases h : c j = 0
  · simp [hzero j h]
  · exact (mul_neg_of_neg_of_pos (hactive j h) (hy j)).le

/-- Directly checking tangency on the nonnegative orthant excludes every
nonconstant affine lift with nonzero intercept from a positive equilibrium. -/
theorem no_affine_equilibrium {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ι → ι → ℝ) (s c l y : ι → ℝ) (b a : ℝ) (hb : b ≠ 0)
    (hc : ∃ i, c i ≠ 0) (hd : ∀ i, B i i < 0) (hy : ∀ i, 0 < y i)
    (tangent : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) →
      (∑ i, c i * x i * (s i + ∑ j, B i j * x j)) =
        (b + ∑ i, c i * x i) * (a + ∑ i, l i * x i)) :
    a + ∑ i, l i * y i ≠ 0 := by
  have const : b*a = 0 := by simpa using (tangent 0 (by simp)).symm
  have axis (i : ι) (t : ℝ) (ht : 0 ≤ t) :
      c i*t*(s i+B i i*t) = (b+c i*t)*(a+l i*t) := by
    let e : ι → ℝ := fun j => if i = j then t else 0
    have h := tangent e (fun j => by dsimp [e]; split <;> simp_all)
    simpa [e, mul_ite, ite_mul] using h
  have terms (i : ι) : (b*l i+a*c i = c i*s i) ∧ (c i*B i i = c i*l i) := by
    constructor <;> nlinarith only [axis i 1 (by norm_num), axis i 2 (by norm_num), const]
  exact (negative_at_positive_point b a c s l (fun i => B i i) y hb hc const
    (fun i => (terms i).1) (fun i => (terms i).2) hd hy).ne



/-- For a homogeneous combination of two coordinates, the off-diagonal
tangency equation and equality of growth at a lifted equilibrium force
both row differences to vanish. The coefficient signs are unrestricted. -/
theorem two_coordinate_rows_equal (c d u v a b : ℝ) (hc : c ≠ 0)
    (hpositive : 0 < c*u + d*v) (htangent : d*a = c*b)
    (hequilibrium : a*u + b*v = 0) : a = 0 ∧ b = 0 := by
  have zero : a * (c*u + d*v) = 0 := by
    calc
      _ = c * (a*u + b*v) := by nlinarith only [congrArg (fun t : ℝ => t*v) htangent]
      _ = 0 := by rw [hequilibrium, mul_zero]
  have ha := (mul_eq_zero.mp zero).resolve_right hpositive.ne'
  have hb : b = 0 := by
    rw [ha, mul_zero] at htangent
    exact (mul_eq_zero.mp htangent.symm).resolve_left hc
  exact ⟨ha,hb⟩

/-- Two positive abundance sums with the same per-capita term and the
same additive input have an explicit relative-difference derivative. -/
theorem relative_difference_derivative {B C : ℝ → ℝ} {t h e : ℝ}
    (hb : 0 < B t) (db : HasDerivAt B (h * B t + e) t)
    (dc : HasDerivAt C (h * C t + e) t) :
    HasDerivAt (fun s => (B s - C s) / B s)
      (-(e / B t) * ((B t-C t)/B t)) t := by
  convert (db.sub dc).div db hb.ne' using 1
  simp only [Pi.sub_apply]
  field_simp
  ring

/-- A lower bound on the cross-group input gives a quantitative rate of
contraction, even when one of the positive abundance sums varies in time. -/
theorem relative_difference_bound (B C h E : ℝ → ℝ) (κ : ℝ)
    (hb : ∀ t, 0 < B t) (hB : Continuous B) (hC : Continuous C) (hE : Continuous E)
    {T : ℝ} (hT : 0 ≤ T)
    (db : ∀ t ∈ Set.Ioo 0 T, HasDerivAt B (h t * B t + E t) t)
    (dc : ∀ t ∈ Set.Ioo 0 T, HasDerivAt C (h t * C t + E t) t)
    (cut : ∀ t ∈ Set.Icc 0 T, κ * B t * C t ≤ E t) :
    |(B T-C T)/B T| ≤ |(B 0-C 0)/B 0| * Real.exp (-(κ * ∫ t in (0:ℝ)..T, C t)) := by
  let f := fun t => (B t-C t)/B t
  let g := fun t => -(E t/B t)
  have hf : Continuous f := (hB.sub hC).div hB (fun t => (hb t).ne')
  have hg : Continuous g := (hE.div hB (fun t => (hb t).ne')).neg
  have evolution := Maths.SixSpeciesClassification.TerminalTrap.coordinate_evolution f g hf hg hT
    (fun t ht => by
      simpa only [f, g, mul_comm] using
        relative_difference_derivative (hb t) (db t ht) (dc t ht))
  have bound : (∫ t in (0:ℝ)..T, g t) ≤ -(κ * ∫ t in (0:ℝ)..T, C t) := by
    calc
      _ ≤ ∫ t in (0:ℝ)..T, (-κ)*C t := by
        apply intervalIntegral.integral_mono_on hT (hg.intervalIntegrable ..)
          ((continuous_const.mul hC).intervalIntegrable ..)
        intro t ht
        change -(E t/B t) ≤ (-κ)*C t
        rw [neg_mul, neg_le_neg_iff]
        apply (le_div_iff₀ (hb t)).mpr
        simpa only [mul_assoc, mul_comm, mul_left_comm] using cut t ht
      _ = _ := by rw [intervalIntegral.integral_const_mul, neg_mul]
  change |f T| ≤ |f 0| * _
  rw [evolution, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr bound) (abs_nonneg _)



end Maths.SixSpeciesClassification.AffineLift
