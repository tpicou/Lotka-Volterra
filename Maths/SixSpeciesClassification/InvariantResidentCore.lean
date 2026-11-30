import Maths.SixSpeciesClassification.ProfileACompactFlow
import Mathlib.Dynamics.Ergodic.Conservative

/-! Invariance upgrades almost-everywhere eventual resident bounds to
almost-everywhere bounds at the current state. Poincare recurrence removes
the transient part; no complete-orbit classification is assumed. -/

open Set Filter Function Topology MeasureTheory

namespace Maths.SixSpeciesClassification.InvariantResidentCore
noncomputable section

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- A finite invariant measure cannot give positive mass to a measurable
sublevel that almost every trajectory eventually leaves forever. -/
theorem ae_lower_of_eventually_iterates (F : X → X)
    (invariant : MeasurePreserving F μ μ) (V : X → ℝ) (hV : Measurable V) (d : ℝ)
    (eventual : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, d ≤ V (F^[n] x)) :
    ∀ᵐ x ∂μ, d ≤ V x := by
  have recurrence := invariant.conservative.ae_mem_imp_frequently_image_mem
    (hV (measurableSet_Iio (a := d))).nullMeasurableSet
  filter_upwards [eventual,recurrence] with x hx hr
  by_contra! hsmall
  have frequent : ∃ᶠ n : ℕ in atTop, V (F^[n] x) < d := hr hsmall
  exact frequent (hx.mono (fun n hn => not_lt.mpr hn))

/-- The same current-state bound follows from an eventual real-time
bound for a semiflow, using only invariance of its time-one map. -/
theorem ae_lower_of_eventually_flow (F : ℝ → X → X)
    (h0 : ∀ x, F 0 x = x)
    (hadd : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    (invariant : MeasurePreserving (F 1) μ μ)
    (V : X → ℝ) (hV : Measurable V) (d : ℝ)
    (eventual : ∀ᵐ x ∂μ, ∀ᶠ t : ℝ in atTop, d ≤ V (F t x)) :
    ∀ᵐ x ∂μ, d ≤ V x := by
  have iteration (x : X) (n : ℕ) : (F 1)^[n] x = F (n:ℝ) x := by
    induction n with
    | zero => simpa using (h0 x).symm
    | succ n ih =>
      rw [iterate_succ_apply',ih,hadd 1 zero_le_one _ (by positivity),
        Nat.cast_add,Nat.cast_one]
  apply ae_lower_of_eventually_iterates μ (F 1) invariant V hV d
  filter_upwards [eventual] with x hx
  simpa only [iteration] using tendsto_natCast_atTop_atTop.eventually hx

end
end Maths.SixSpeciesClassification.InvariantResidentCore
