import Maths.LotkaVolterraObstructions.FamilyFlow
import Maths.LotkaVolterraObstructions.RelayChain
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! On the face x₃ = 0, convert the logarithmic rate certificate for the
actual relay field to exponential extinction and integrability of x₄. -/
namespace RelayChain.HardFace

open Family Set MeasureTheory Filter
open scoped Topology
noncomputable section

def Interior {m : ℕ} (z : State m) : Prop :=
  z (.inl 2) = 0 ∧ ∀ i : Species m, i ≠ .inl 2 → 0 < z i

def Forward {m : ℕ} (x : ℝ → State m) : Prop :=
  ∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun s => x s i) (field (x t) i) t

/-- Logarithm of the extinction certificate, indexed by the actual relay coordinates. -/
def balance {m : ℕ} (z : State m) : ℝ :=
  144*Real.log (z (.inl 0)) - 72*Real.log (z (.inl 1)) + Real.log (z (.inl 3))
    - 24*(Real.log (z (.inl 4)) + ∑ j : Fin m, Real.log (z (.inr j)))

theorem balance_deriv {m : ℕ} {x : ℝ → State m} (hsol : Forward x)
    {t : ℝ} (ht : 0 ≤ t) (hp : Interior (x t)) :
    HasDerivAt (fun s => balance (x s)) (-23-865*x t (.inl 3)) t := by
  have hlog (i : Species m) (hi : i ≠ .inl 2) :
      HasDerivAt (fun s => Real.log (x s i)) (rate (x t) i) t :=
    RelayChain.logRate (hp.2 i hi) (hsol t ht i)
  have hz : HasDerivAt (fun s => ∑ j : Fin m, Real.log (x s (.inr j)))
      (∑ j : Fin m, rate (x t) (.inr j)) t :=
    HasDerivAt.fun_sum (fun j _ => hlog (.inr j) (by simp))
  have hd := ((((hlog (.inl 0) (by simp only [ne_eq, Sum.inl.injEq]; decide)).const_mul 144).sub
    ((hlog (.inl 1) (by simp only [ne_eq, Sum.inl.injEq]; decide)).const_mul 72)).add (hlog (.inl 3) (by simp only [ne_eq, Sum.inl.injEq]; decide))).sub
    (((hlog (.inl 4) (by simp only [ne_eq, Sum.inl.injEq]; decide)).add hz).const_mul 24)
  rw [← Family.hardFaceCancellation (x t) hp.1]
  exact hd

/-- Uniform upper bounds on the coordinates and a positive lower bound on x₁
suffice. The resulting multiplicative decay constant depends on the initial point. -/
theorem fourth_decay {m : ℕ} {x : ℝ → State m} (hsol : Forward x)
    (hface : ∀ t, 0 ≤ t → Interior (x t)) {a B : ℝ} (ha : 0 < a)
    (hlower : ∀ t, 0 ≤ t → a ≤ x t (.inl 0))
    (hupper : ∀ t, 0 ≤ t → ∀ i, x t i ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, 0 ≤ t → x t (.inl 3) ≤ C*Real.exp (-23*t) := by
  let K := balance (x 0) - 144*Real.log a
    + 72*Real.log B + 24*(Real.log B + (m : ℝ)*Real.log B)
  refine ⟨Real.exp K, Real.exp_pos _, ?_⟩
  intro t ht
  have pos (i : Species m) (hi : i ≠ .inl 2) := (hface t ht).2 i hi
  have h := RelayChain.ratioDecay (L := fun s => balance (x s))
    (fun s hs => balance_deriv hsol hs (hface s hs))
    (fun s hs => ((hface s hs).2 (.inl 3) (by simp only [ne_eq, Sum.inl.injEq]; decide)).le) ht
  rw [← Real.exp_add, Real.exp_le_exp] at h
  have hl := Real.log_le_log ha (hlower t ht)
  have h2 := Real.log_le_log (pos (.inl 1) (by simp only [ne_eq, Sum.inl.injEq]; decide)) (hupper t ht (.inl 1))
  have h5 := Real.log_le_log (pos (.inl 4) (by simp only [ne_eq, Sum.inl.injEq]; decide)) (hupper t ht (.inl 4))
  have hz : (∑ j : Fin m, Real.log (x t (.inr j))) ≤ (m : ℝ)*Real.log B := by
    calc
      _ ≤ ∑ _j : Fin m, Real.log B := Finset.sum_le_sum (fun j _ =>
        Real.log_le_log (pos (.inr j) (by simp)) (hupper t ht (.inr j)))
      _ = _ := by simp
  have hlog : Real.log (x t (.inl 3)) ≤ K + (-23*t) := by
    dsimp [K]
    unfold balance at h ⊢
    linarith
  simpa only [Real.exp_log (pos (.inl 3) (by simp only [ne_eq, Sum.inl.injEq]; decide)), Real.exp_add]
    using Real.exp_le_exp.mpr hlog

/-- The exponentially small forcing of the resident subsystem has finite integral. -/
private theorem exp_drift_integrable :
    IntegrableOn (fun t : ℝ => Real.exp (-23*t)) (Ioi 0) := by
  have hc : Continuous (fun t : ℝ => Real.exp (-23*t)) := by fun_prop
  have hd (s : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (-23*t)/(-23)) (Real.exp (-23*s)) s := by
    convert (((hasDerivAt_id s).const_mul (-23 : ℝ)).exp.div_const (-23)) using 1 <;> simp [id]
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded 1 0
    (fun b : ℝ => (hc.intervalIntegrable 0 b).1) (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop) ?_
  filter_upwards with b
  simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable 0 b)]
  simp only [mul_zero, Real.exp_zero]
  linarith [Real.exp_pos (-23*b)]

/-- The fourth population vanishes and gives integrable forcing on the remaining rows. -/
theorem fourth_limit_integrable {m : ℕ} {x : ℝ → State m} (hsol : Forward x)
    (hface : ∀ t, 0 ≤ t → Interior (x t)) {a B : ℝ} (ha : 0 < a)
    (hlower : ∀ t, 0 ≤ t → a ≤ x t (.inl 0))
    (hupper : ∀ t, 0 ≤ t → ∀ i, x t i ≤ B) :
    Tendsto (fun t => x t (.inl 3)) atTop (𝓝 0) ∧
      IntegrableOn (fun t => x t (.inl 3)) (Ici (0 : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := fourth_decay hsol hface ha hlower hupper
  have pos (t : ℝ) (ht : 0 ≤ t) := ((hface t ht).2 (.inl 3) (by simp only [ne_eq, Sum.inl.injEq]; decide)).le
  have hm : Tendsto (fun t : ℝ => -23*t) atTop atBot := by
    apply tendsto_atBot.2
    intro b
    filter_upwards [eventually_ge_atTop (-b/23)] with t ht
    linarith
  constructor
  · apply squeeze_zero' _ _ (by simpa [Function.comp_def] using
        (Real.tendsto_exp_atBot.comp hm).const_mul C)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using pos t ht
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using (by simpa only [neg_mul] using hbound t ht)
  · have measurable : AEStronglyMeasurable (fun t => x t (.inl 3))
        (volume.restrict (Ici (0 : ℝ))) := by
      apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ici
      exact fun t ht => (hsol t ht (.inl 3)).continuousAt.continuousWithinAt
    have he : IntegrableOn (fun t : ℝ => C*Real.exp (-23*t)) (Ici (0 : ℝ)) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact exp_drift_integrable.const_mul C
    apply he.mono' measurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with t ht
    simpa [Real.norm_eq_abs, abs_of_nonneg (pos t ht)] using hbound t ht

theorem interior_nonnegative {m : ℕ} {z : State m} (hz : Interior z) : 0 ≤ z := by
  intro i
  by_cases hi : i = .inl 2
  · simp [hi, hz.1]
  · exact (hz.2 _ hi).le

theorem interior_forward {m : ℕ} {x : ℝ → State m} (hx : Solution x) (h₀ : Interior (x 0))
    {t : ℝ} (ht : 0 ≤ t) : Interior (x t) :=
  ⟨(Family.support hx (.inl 2) ht).1.mpr h₀.1,
   fun i hi => (Family.support hx i ht).2.mpr (h₀.2 i hi)⟩

theorem solution_mem_box {m : ℕ} {x : ℝ → State m} (hx : Solution x) (h₀ : Interior (x 0))
    {t : ℝ} (ht : 0 ≤ t) : x t ∈ Icc 0 (Family.upper m (max 3 ‖x 0‖)) := by
  obtain ⟨y, _, _, box, unique⟩ := Family.global_solution (x 0) (interior_nonnegative h₀)
  rw [unique x rfl hx t ht]
  exact box t ht

/-- End-to-end extinction on the hard face from a relative-interior starting
point. Both the positively bounded denominator and the population upper bounds
are deduced from the actual finite-dimensional system. -/
theorem fourth_extinction {m : ℕ} {x : ℝ → State m} (hx : Solution x) (h₀ : Interior (x 0)) :
    (∃ C : ℝ, 0 < C ∧ ∀ t, 0 ≤ t → x t (.inl 3) ≤ C*Real.exp (-23*t)) ∧
    Tendsto (fun t => x t (.inl 3)) atTop (𝓝 0) ∧
    IntegrableOn (fun t => x t (.inl 3)) (Ici (0 : ℝ)) := by
  have hface (t : ℝ) (ht : 0 ≤ t) : Interior (x t) :=
    interior_forward hx h₀ ht
  have lower (t : ℝ) (ht : 0 ≤ t) :=
    Family.first_lower hx (fun s hs => interior_nonnegative (hface s hs)) ht
  have upperBound (t : ℝ) (ht : 0 ≤ t) (i : Species m) :
      x t i ≤ ‖Family.upper m (max 3 ‖x 0‖)‖ := by
    have bound := (solution_mem_box hx h₀ ht).2 i
    exact bound.trans ((le_abs_self _).trans (norm_le_pi_norm (Family.upper m (max 3 ‖x 0‖)) i))
  have forward : Forward x := fun t ht i => hasDerivAt_pi.mp (hx t ht) i
  have positive : 0 < min 1 (x 0 (.inl 0)) :=
    lt_min zero_lt_one (h₀.2 _ (by simp only [ne_eq, Sum.inl.injEq]; decide))
  exact ⟨fourth_decay forward hface positive lower upperBound,
    fourth_limit_integrable forward hface positive lower upperBound⟩

end
end RelayChain.HardFace

#print axioms RelayChain.HardFace.fourth_extinction
