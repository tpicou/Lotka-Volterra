import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Convergence of the gap between Darboux pools -/
namespace Maths.SixSpeciesClassification.DarbouxBounded

open Set Filter Topology MeasureTheory

private theorem primitive_derivative {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun s => ∫ u in (0:ℝ)..s, f u) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

/-- Dividing the larger pool by the smaller one provides an integrable
bound on the gap, even when the smaller pool tends to zero. -/
theorem ordered_pool_gap (L S h E : ℝ → ℝ) (κ : ℝ) (hk : 0 < κ)
    (hL : Continuous L) (hS : Continuous S) (hh : Continuous h)
    (positive : ∀ t ≥ 0, 0 < S t) (order : ∀ t ≥ 0, S t ≤ L t)
    (dL : ∀ t > 0, HasDerivAt L (h t * L t + E t) t)
    (dS : ∀ t > 0, HasDerivAt S (h t * S t + E t) t)
    (flux : ∀ t ≥ 0, κ * (L t * S t) ≤ E t)
    (bound : ∃ C : ℝ, ∀ t ≥ 0, ‖h t‖ ≤ C) :
    (∀ T ≥ 0, κ * (∫ t in (0:ℝ)..T, L t-S t) ≤ L 0/S 0 - 1) ∧
      κ * (∫ t in Ioi (0:ℝ), L t-S t) ≤ L 0/S 0 - 1 ∧
      IntegrableOn (fun t => L t - S t) (Ioi 0) ∧
      Tendsto (fun t => L t - S t) atTop (𝓝 0) := by
  let D (t : ℝ) := L t - S t
  have hD : Continuous D := hL.sub hS
  let V (t : ℝ) := L t / S t - 1 + κ * ∫ u in (0:ℝ)..t, D u
  have dV (t : ℝ) (ht : 0 < t) :
      HasDerivAt V (((h t*L t+E t)*S t-L t*(h t*S t+E t))/(S t)^2 + κ*D t) t := by
    exact (((dL t ht).div (dS t ht) (positive t ht.le).ne').sub_const 1).add
      ((primitive_derivative hD t).const_mul κ)
  have anti : AntitoneOn V (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · have cr : ContinuousOn (fun t => L t / S t) (Ici 0) :=
        hL.continuousOn.div hS.continuousOn (fun t ht => (positive t ht).ne')
      exact (cr.sub continuousOn_const).add (continuousOn_const.mul
        (intervalIntegral.differentiable_integral_of_continuous hD).continuous.continuousOn)
    · rw [interior_Ici]
      exact fun t ht => (dV t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      rw [(dV t ht).deriv]
      have s := positive t (le_of_lt ht)
      have gap := sub_nonneg.mpr (order t (le_of_lt ht))
      have mult := mul_le_mul_of_nonneg_right (flux t (le_of_lt ht)) gap
      have quad := mul_nonneg (mul_nonneg hk.le s.le) (sq_nonneg (L t-S t))
      change _ + κ * (L t-S t) ≤ 0
      rw [← le_neg_iff_add_nonpos_right, div_le_iff₀ (sq_pos_of_pos s)]
      nlinarith only [mult, quad]
  have finite (T : ℝ) (hT : 0 ≤ T) : κ * (∫ t in (0:ℝ)..T, D t) ≤ L 0/S 0 - 1 := by
    have drop := anti (mem_Ici.mpr (le_refl (0:ℝ))) (mem_Ici.mpr hT) hT
    have above : 1 ≤ L T / S T := (one_le_div (positive T hT)).mpr (order T hT)
    simp [V] at drop
    linarith
  refine ⟨finite, ?_⟩
  have fint : IntegrableOn D (Ioi 0) := by
    apply integrableOn_Ioi_of_intervalIntegral_norm_bounded ((L 0/S 0-1)/κ) 0
      (b := fun t : ℝ => t) (fun t => hD.integrableOn_Ioc) tendsto_id
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have eq : (∫ u in (0:ℝ)..t, ‖D u‖) = ∫ u in (0:ℝ)..t, D u := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le ht] at hu
      exact Real.norm_of_nonneg (sub_nonneg.mpr (order u hu.1))
    rw [eq, le_div_iff₀ hk, mul_comm]
    exact finite t ht
  have total : κ * (∫ t in Ioi (0:ℝ), D t) ≤ L 0/S 0 - 1 := by
    apply le_of_tendsto ((intervalIntegral_tendsto_integral_Ioi 0 fint
      (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)).const_mul κ)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using finite t ht
  refine ⟨total, fint, ?_⟩
  obtain ⟨C, hC⟩ := bound
  have fdint : IntegrableOn (fun t => h t * D t) (Ioi 0) := by
    apply fint.bdd_mul hh.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hC t (le_of_lt ht)
  apply tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (f' := fun t => h t*D t) _ fdint fint
  intro t ht
  convert! (dL t ht).sub (dS t ht) using 1
  dsimp [D]
  ring

/-- The common additive flux cancels in the difference equation. Its
integrating factor preserves the initial ordering of the two pools. -/
theorem pool_order (B C h E : ℝ → ℝ) (hB : Continuous B) (hC : Continuous C)
    (hh : Continuous h) (dB : ∀ t > 0, HasDerivAt B (h t*B t + E t) t)
    (dC : ∀ t > 0, HasDerivAt C (h t*C t + E t) t) (initial : C 0 ≤ B 0) :
    ∀ t ≥ 0, C t ≤ B t := by
  let H (t : ℝ) := ∫ u in (0:ℝ)..t, h u
  let F (t : ℝ) := (B t - C t) * Real.exp (-H t)
  have hH : Continuous H := (intervalIntegral.differentiable_integral_of_continuous hh).continuous
  have cont : Continuous F := (hB.sub hC).mul (Real.continuous_exp.comp hH.neg)
  have constant (t : ℝ) (ht : 0 < t) : HasDerivAt F 0 t := by
    have dh : HasDerivAt H (h t) t := primitive_derivative hh t
    convert! ((dB t ht).sub (dC t ht)).mul dh.neg.exp using 1
    dsimp [F]
    ring
  intro t ht
  have v := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := F) (f' := fun _ => 0)
    ht cont.continuousOn (fun u hu => constant u hu.1) intervalIntegrable_const
  have eq : (B t-C t)*Real.exp (-H t) = B 0-C 0 := by
    simpa [F,H] using (sub_eq_zero.mp (by simpa using v.symm : F t - F 0 = 0))
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (eq.symm ▸ sub_nonneg.mpr initial)
    (Real.exp_pos _))

/-- Two positive pools with a shared cofactor and flux at least κBC have
integrable gap and asymptotically agree whenever their cofactor is bounded.
Bounded ecological trajectories have a bounded affine cofactor. -/
theorem pool_gap_tends_to_zero (B C h E : ℝ → ℝ) (κ : ℝ) (hk : 0 < κ)
    (hB : Continuous B) (hC : Continuous C) (hh : Continuous h)
    (bpos : ∀ t ≥ 0, 0 < B t) (cpos : ∀ t ≥ 0, 0 < C t)
    (dB : ∀ t > 0, HasDerivAt B (h t*B t + E t) t)
    (dC : ∀ t > 0, HasDerivAt C (h t*C t + E t) t)
    (flux : ∀ t ≥ 0, κ*(B t*C t) ≤ E t)
    (bound : ∃ M : ℝ, ∀ t ≥ 0, ‖h t‖ ≤ M) :
    IntegrableOn (fun t => B t-C t) (Ioi 0) ∧
      Tendsto (fun t => B t-C t) atTop (𝓝 0) := by
  rcases le_total (C 0) (B 0) with order | order
  · exact (ordered_pool_gap B C h E κ hk hB hC hh cpos
      (pool_order B C h E hB hC hh dB dC order) dB dC flux bound).2.2
  · obtain ⟨_, _, hi, hl⟩ := ordered_pool_gap C B h E κ hk hC hB hh bpos
      (pool_order C B h E hC hB hh dC dB order) dC dB
      (fun t ht => by simpa [mul_comm (C t) (B t)] using flux t ht) bound
    have hneg := hi.neg
    change IntegrableOn (fun t => -(C t - B t)) (Ioi 0) at hneg
    exact ⟨by simpa only [neg_sub] using hneg,
      by simpa only [Pi.neg_apply, neg_sub, neg_zero] using hl.neg⟩

end Maths.SixSpeciesClassification.DarbouxBounded
