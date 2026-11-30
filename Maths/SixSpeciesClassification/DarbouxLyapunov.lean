import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith

/-! # Lyapunov decay under integrable per-capita forcing -/
namespace Maths.SixSpeciesClassification.DarbouxLyapunov

open Set Filter Topology MeasureTheory

private theorem integrable_decay (D : ℝ → ℝ) (continuous : Continuous D)
    (uniform : UniformContinuousOn D (Ici 0)) (nonneg : ∀ t ≥ 0, 0 ≤ D t)
    (finite : IntegrableOn D (Ioi 0)) : Tendsto D atTop (𝓝 0) := by
  have F := intervalIntegral_tendsto_integral_Ioi 0 finite
    (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ, hd, close⟩ := Metric.uniformContinuousOn_iff_le.mp uniform (ε/2) (by linarith)
  have shift : Tendsto (fun t : ℝ => t+δ) atTop atTop :=
    tendsto_atTop_mono (fun t => le_add_of_nonneg_right hd.le) tendsto_id
  have tail : Tendsto (fun t : ℝ => ∫ x in t..t+δ, D x) atTop (𝓝 0) := by
    have H := (F.comp shift).sub F
    simpa only [Function.comp_apply, id_eq, sub_self,
      intervalIntegral.integral_interval_sub_left (continuous.intervalIntegrable _ _)
        (continuous.intervalIntegrable _ _)] using H
  have small := (tendsto_order.mp tail).2 (δ*(ε/2)) (mul_pos hd (by linarith))
  filter_upwards [small,eventually_ge_atTop (0:ℝ)] with t ht h0
  have lower : (∫ x in t..t+δ, D t-ε/2) ≤ ∫ x in t..t+δ, D x := by
    apply intervalIntegral.integral_mono_on (le_add_of_nonneg_right hd.le)
      intervalIntegrable_const (continuous.intervalIntegrable _ _)
    intro x hx
    obtain ⟨hx0,hx1⟩ := hx
    have near : dist t x ≤ δ := by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
    have hdif := close t h0 x (h0.trans hx0) near
    rw [Real.dist_eq, abs_le] at hdif
    linarith [hdif.2]
  rw [intervalIntegral.integral_const, smul_eq_mul] at lower
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (nonneg t h0)]
  nlinarith [lower.trans_lt ht]

/-- A nonnegative Lyapunov function whose derivative controls the squared
distance up to an integrable perturbation forces that distance to vanish.
Here D denotes the squared distance, and uniform continuity holds along
bounded orbits of a polynomial vector field. -/
theorem lyapunov_transfer (V D P : ℝ → ℝ) (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (vcont : Continuous V) (dcont : Continuous D) (pcont : Continuous P)
    (uniform : UniformContinuousOn D (Ici 0)) (vnonneg : ∀ t ≥ 0, 0 ≤ V t)
    (dnonneg : ∀ t ≥ 0, 0 ≤ D t) (force : IntegrableOn P (Ioi 0))
    (vderiv : ∀ t > 0, DifferentiableAt ℝ V t)
    (drop : ∀ t > 0, deriv V t ≤ -c * D t + C * |P t|) :
    IntegrableOn D (Ioi 0) ∧ Tendsto D atTop (𝓝 0) := by
  let X (t : ℝ) := V t + c * (∫ x in (0:ℝ)..t, D x) - C * ∫ x in (0:ℝ)..t, |P x|
  have primitive {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
      HasDerivAt (fun s => ∫ u in (0:ℝ)..s, f u) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have dx (t : ℝ) (ht : 0 < t) :
      HasDerivAt X (deriv V t + c*D t - C*|P t|) t :=
    ((vderiv t ht).hasDerivAt.add ((primitive dcont t).const_mul c)).sub
      ((primitive pcont.abs t).const_mul C)
  have anti : AntitoneOn X (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact ((vcont.add (continuous_const.mul
        (intervalIntegral.differentiable_integral_of_continuous dcont).continuous)).sub
        (continuous_const.mul (intervalIntegral.differentiable_integral_of_continuous
          pcont.abs).continuous)).continuousOn
    · rw [interior_Ici]
      exact fun t ht => (dx t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      rw [(dx t ht).deriv]
      linarith [drop t ht]
  let M := ∫ t in Ioi (0:ℝ), |P t|
  have finite : IntegrableOn D (Ioi 0) := by
    apply integrableOn_Ioi_of_intervalIntegral_norm_bounded ((V 0 + C*M)/c) 0
      (b := fun t : ℝ => t) (fun t => dcont.integrableOn_Ioc) tendsto_id
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have floor := anti (mem_Ici.mpr (le_refl (0:ℝ))) (mem_Ici.mpr ht) ht
    simp [X] at floor
    have bound : (∫ x in (0:ℝ)..t, |P x|) ≤ M := by
      rw [intervalIntegral.integral_of_le ht]
      exact setIntegral_mono_set force.norm (ae_of_all _ fun x => abs_nonneg (P x))
        (ae_of_all _ fun _ hx => hx.1)
    have normeq : (∫ x in (0:ℝ)..t, ‖D x‖) = ∫ x in (0:ℝ)..t, D x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le ht] at hx
      exact Real.norm_of_nonneg (dnonneg x hx.1)
    rw [normeq, le_div_iff₀ hc, mul_comm]
    linarith [vnonneg t ht, mul_le_mul_of_nonneg_left bound hC]
  exact ⟨finite, integrable_decay D dcont uniform dnonneg finite⟩

end Maths.SixSpeciesClassification.DarbouxLyapunov
