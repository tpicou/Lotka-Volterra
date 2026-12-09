import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! Convergence of a positive logistic population driven by an input with
a strictly positive limit. No derivative of the input is required. -/
namespace RelayChain
open Set Filter Topology

private theorem upper_of_eventual_linear_drift {y d : ℝ → ℝ} {c v b : ℝ}
    (hc : 0 < c) (hvb : v < b)
    (drift : ∀ᶠ t in atTop, HasDerivAt y (d t) t ∧ d t + c*(y t-v) ≤ 0) :
    ∀ᶠ t in atTop, y t < b := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 drift
  let F := fun t => Real.exp (c*t) * (y t-v)
  have hdiff (t : ℝ) (ht : T ≤ t) :
      HasDerivAt F (Real.exp (c*t)*(d t + c*(y t-v))) t := by
    convert (((hasDerivAt_id t).const_mul c).exp.mul
      ((hT t ht).1.sub_const v)) using 1 <;> first | rfl | (simp; ring)
  have hm : AntitoneOn F (Ici T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun t ht => (hdiff t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hdiff t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hT t (interior_subset ht)).2)
  have bound (t : ℝ) (ht : T ≤ t) : y t ≤ v + F T * Real.exp (-(c*t)) := by
    have h := hm (show T ≤ T from le_rfl) ht ht
    have h' : y t - v ≤ F T / Real.exp (c*t) :=
      (le_div_iff₀ (Real.exp_pos _)).2 (by simpa only [F, mul_comm] using h)
    rwa [Real.exp_neg, ← div_eq_mul_inv, ← sub_le_iff_le_add']
  have he : Tendsto (fun t : ℝ => Real.exp (-(c*t))) atTop (𝓝 0) := by
    simpa [Function.comp_def, neg_mul] using
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)))
  have hlim : Tendsto (fun t : ℝ => v + F T * Real.exp (-(c*t))) atTop (𝓝 v) := by
    simpa using (he.const_mul (F T)).const_add v
  filter_upwards [hlim.eventually_lt_const hvb, eventually_ge_atTop T] with t ht htT
  exact (bound t htT).trans_lt ht

theorem logistic_tendsto {y a : ℝ → ℝ} {A : ℝ} (hA : 0 < A)
    (hp : ∀ t ≥ 0, 0 < y t) (ha : Tendsto a atTop (𝓝 A))
    (ode : ∀ t ≥ 0, HasDerivAt y (y t * (a t-y t)) t) :
    Tendsto y atTop (𝓝 A) := by
  let r := fun t => (y t)⁻¹
  have hr (t : ℝ) (ht : 0 ≤ t) : HasDerivAt r (1-a t*r t) t := by
    convert (ode t ht).inv (hp t ht).ne' using 1
    dsimp [r]
    field_simp [(hp t ht).ne']
    ring
  have hrp (t : ℝ) (ht : 0 ≤ t) : 0 < r t := inv_pos.mpr (hp t ht)
  have lim : Tendsto r atTop (𝓝 A⁻¹) := by
    apply tendsto_order.2
    constructor
    · intro b hb
      let v := (max 0 b + A⁻¹)/2
      have hmax : max 0 b < A⁻¹ := max_lt (inv_pos.mpr hA) hb
      have hv : 0 < v := by dsimp [v]; linarith [le_max_left (0:ℝ) b, inv_pos.mpr hA]
      have hvb : b < v := by dsimp [v]; linarith [le_max_right (0:ℝ) b]
      have hva : v < A⁻¹ := by dsimp [v]; linarith
      have hav : A < v⁻¹ := by simpa using (inv_lt_inv₀ (inv_pos.mpr hA) hv).2 hva
      have h := upper_of_eventual_linear_drift (y := fun t => -r t)
        (d := fun t => -(1-a t*r t)) (c := v⁻¹) (v := -v) (b := -b)
        (inv_pos.mpr hv) (neg_lt_neg hvb) (by
          filter_upwards [ha.eventually_lt_const hav, eventually_ge_atTop (0:ℝ)] with t ht ht0
          refine ⟨(hr t ht0).neg, ?_⟩
          have hrat := mul_le_mul_of_nonneg_right ht.le (hrp t ht0).le
          have he : v⁻¹ * v = 1 := inv_mul_cancel₀ hv.ne'
          linarith only [hrat, he])
      simpa using h
    · intro b hb
      let v := (A⁻¹ + b)/2
      have hva : A⁻¹ < v := by dsimp [v]; linarith
      have hv : 0 < v := (inv_pos.mpr hA).trans hva
      have hvb : v < b := by dsimp [v]; linarith
      have hav : v⁻¹ < A := by simpa using (inv_lt_inv₀ hv (inv_pos.mpr hA)).2 hva
      apply upper_of_eventual_linear_drift (y := r) (d := fun t => 1-a t*r t)
        (inv_pos.mpr hv) hvb
      filter_upwards [ha.eventually_const_lt hav, eventually_ge_atTop (0:ℝ)] with t ht ht0
      refine ⟨hr t ht0, ?_⟩
      have hrat := mul_le_mul_of_nonneg_right ht.le (hrp t ht0).le
      have he : v⁻¹ * v = 1 := inv_mul_cancel₀ hv.ne'
      linarith only [hrat, he]
  simpa [r] using lim.inv₀ (inv_ne_zero hA.ne')

theorem logistic_extinct {y a : ℝ → ℝ} {A : ℝ} (hA : A < 0)
    (hp : ∀ t ≥ 0, 0 ≤ y t) (ha : Tendsto a atTop (𝓝 A))
    (ode : ∀ t ≥ 0, HasDerivAt y (y t * (a t-y t)) t) :
    Tendsto y atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using hb.trans_le (hp t ht)
  · intro b hb
    apply upper_of_eventual_linear_drift (d := fun t => y t * (a t-y t))
      (c := -A/2) (by linarith) hb
    filter_upwards [ha.eventually_lt_const (show A < A/2 by linarith),
      eventually_ge_atTop (0:ℝ)] with t hl ht
    refine ⟨ode t ht, ?_⟩
    nlinarith [mul_nonneg (hp t ht) (sub_nonneg.mpr hl.le), sq_nonneg (y t)]

/-- When the input is exactly one, the reciprocal relaxes at rate one. -/
theorem logistic_unit_error {y : ℝ → ℝ} {U : ℝ} (hp : ∀ t ≥ 0, 0 < y t)
    (bound : ∀ t ≥ 0, y t ≤ U)
    (ode : ∀ t ≥ 0, HasDerivAt y (y t*(1-y t)) t) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ≥ 0, |y t-1| ≤ C*Real.exp (-t) := by
  have hU : 0 < U := (hp 0 le_rfl).trans_le (bound 0 le_rfl)
  let F := fun t => ((y t)⁻¹-1)*Real.exp t
  have deriv (t : ℝ) (ht : 0 ≤ t) : HasDerivAt F 0 t := by
    convert (((ode t ht).inv (hp t ht).ne').sub_const 1).mul (Real.hasDerivAt_exp t) using 1
    simp only [Pi.inv_apply]
    field_simp [(hp t ht).ne']
    ring
  refine ⟨U*|F 0| + 1, by positivity, ?_⟩
  intro t ht
  have same : F t = F 0 := constant_of_has_deriv_right_zero (a := 0) (b := t)
    (fun s hs => (deriv s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (deriv s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  have ey : (1-y t) = y t * F 0 * Real.exp (-t) := by
    rw [← same, Real.exp_neg]
    dsimp [F]
    field_simp [(hp t ht).ne', (Real.exp_pos t).ne']
  rw [abs_sub_comm, ey, abs_mul, abs_mul, abs_of_pos (hp t ht), abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact (mul_le_mul_of_nonneg_right (bound t ht) (abs_nonneg _)).trans (by linarith)

end RelayChain
#print axioms RelayChain.logistic_tendsto
