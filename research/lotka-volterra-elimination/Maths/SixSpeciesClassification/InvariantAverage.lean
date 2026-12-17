import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform time averages on a compact semiflow

If every invariant Borel probability gives a continuous observable a mean below
a fixed threshold, some positive orbit segment beats that threshold uniformly
over all starting points. Only nonnegative times enter the semigroup law. A
one-sided semiflow may be extended constantly to negative times.
-/

open MeasureTheory Set Filter Topology
open Function
open scoped BoundedContinuousFunction ENNReal

namespace Maths.SixSpeciesClassification.TimeAverage

/-- Translating an interval of length T by s changes its unnormalized integral
by at most the contributions of the two end intervals, each of length s. -/
theorem integral_shift_bound {g : ℝ → ℝ} (h : Continuous g) {B s T : ℝ}
    (hB : ∀ r, ‖g r‖ ≤ B) (hs : 0 ≤ s) :
    ‖(∫ r in (0:ℝ)..T, g (r+s)) - ∫ r in (0:ℝ)..T, g r‖ ≤ 2 * B * s := by
  rw [intervalIntegral.integral_comp_add_right, zero_add]
  rw [intervalIntegral.integral_interval_sub_interval_comm'
    (h.intervalIntegrable s (T+s)) (h.intervalIntegrable 0 T) (h.intervalIntegrable s 0)]
  calc
    _ ≤ ‖∫ r in T..T+s, g r‖ + ‖∫ r in 0..s, g r‖ := norm_sub_le _ _
    _ ≤ B * |(T+s)-T| + B * |s-0| := add_le_add
      (intervalIntegral.norm_integral_le_of_norm_le_const (fun r _ => hB r))
      (intervalIntegral.norm_integral_le_of_norm_le_const (fun r _ => hB r))
    _ = _ := by rw [add_sub_cancel_left, sub_zero, abs_of_nonneg hs]; ring

private noncomputable def unitTime : ProbabilityMeasure ℝ :=
  ⟨volume.restrict (Ioc 0 1), ⟨by simp [Real.volume_Ioc]⟩⟩

variable {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]

/-- The normalized time spent along the trajectory from x during [0,T]. -/
noncomputable def occupation (F : ℝ → X → X) (T : ℝ) (x : X) :
    ProbabilityMeasure X := unitTime.map fun r => F (r*T) x

omit [CompactSpace X] in
theorem occupation_integral (F : ℝ → X → X) (hpath : ∀ x, Continuous fun t => F t x)
    (x : X) (g : X →ᵇ ℝ) {T : ℝ} (hT : 0 < T) :
    (∫ y, g y ∂(occupation F T x : Measure X)) =
      T⁻¹ * ∫ t in (0:ℝ)..T, g (F t x) := by
  have hm : Continuous fun r => F (r*T) x := (hpath x).comp (continuous_id.mul_const _)
  rw [occupation, ProbabilityMeasure.toMeasure_map,
    integral_map hm.measurable.aemeasurable g.continuous.aestronglyMeasurable]
  change (∫ r in Ioc (0:ℝ) 1, g (F (r*T) x)) = _
  rw [← intervalIntegral.integral_of_le zero_le_one]
  simpa using (intervalIntegral.integral_comp_mul_right (fun t => g (F t x))
    (a := 0) (b := 1) hT.ne')

omit [CompactSpace X] in
/-- Every weak limit of occupation measures on intervals whose lengths diverge
is invariant. Both the starting states and the interval lengths may vary. -/
theorem occupation_limit_invariant {ι : Type*} {l : Filter ι} [NeBot l]
    (F : ℝ → X → X) (hpath : ∀ x, Continuous fun t => F t x)
    (hspace : ∀ t ≥ 0, Continuous (F t))
    (hadd : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    (x : ι → X) (T : ι → ℝ) (pos : ∀ n, 0 < T n) (grows : Tendsto T l atTop)
    (μ : ProbabilityMeasure X)
    (converges : Tendsto (fun n => occupation F (T n) (x n)) l (𝓝 μ)) :
    ∀ s ≥ 0, MeasurePreserving (F s) μ μ := by
  have lim_int := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp converges
  intro s hs
  refine ⟨(hspace s hs).measurable, ext_of_forall_integral_eq_of_IsFiniteMeasure (fun f => ?_)⟩
  let k := f.compContinuous ⟨F s, hspace s hs⟩
  rw [integral_map (hspace s hs).measurable.aemeasurable f.continuous.aestronglyMeasurable]
  change (∫ y, k y ∂(μ : Measure X)) = _
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique ((lim_int k).sub (lim_int f))
  apply squeeze_zero_norm (a := fun n : ι => (1/T n) * (2 * ‖f‖ * s))
  · intro n
    rw [occupation_integral F hpath _ _ (pos n), occupation_integral F hpath _ _ (pos n),
      ← mul_sub, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (pos n).le), one_div]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (pos n).le)
    have eq : (∫ r in (0:ℝ)..T n, k (F r (x n))) =
        ∫ r in (0:ℝ)..T n, f (F (r+s) (x n)) := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le (pos n).le] at hr
      exact congrArg f (hadd s hs r hr.1 (x n))
    rw [eq]
    exact integral_shift_bound (f.continuous.comp (hpath (x n)))
      (fun r => f.norm_coe_le_norm _) hs
  · simpa [one_div] using (tendsto_inv_atTop_zero.comp grows).mul_const (2 * ‖f‖ * s)

/-- Strict negativity against all invariant probabilities on a compact metric
state space implies that for any prescribed bound there is a common positive
time with the integral strictly below that bound for every initial state.
The additivity law is required only at
nonnegative times. -/
theorem exists_negative_block (F : ℝ → X → X) (hpath : ∀ x, Continuous fun t => F t x)
    (hspace : ∀ t ≥ 0, Continuous (F t))
    (hadd : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    (g : X →ᵇ ℝ) (bound : ℝ)
    (hneg : ∀ μ : ProbabilityMeasure X, (∀ t ≥ 0, MeasurePreserving (F t) μ μ) →
      (∫ x, g x ∂(μ : Measure X)) < 0) :
    ∃ T > (0:ℝ), ∀ x, (∫ t in (0:ℝ)..T, g (F t x)) < bound := by
  classical
  by_contra! bad
  let T (n : ℕ) := (n:ℝ) + 1
  have pos (n : ℕ) : 0 < T n := by dsimp [T]; positivity
  choose x hx using fun n : ℕ => bad (T n) (pos n)
  let seq (n : ℕ) := occupation F (T n) (x n)
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let μ := (u.map seq).lim
  have converges : Tendsto seq u (𝓝 μ) := (u.map seq).le_nhds_lim
  have lim_int := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp converges
  have grows : Tendsto T atTop atTop := by
    exact tendsto_atTop_mono (fun n => le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 by norm_num)) tendsto_natCast_atTop_atTop
  have hinv := occupation_limit_invariant F hpath hspace hadd x T pos
    (grows.mono_left (Ultrafilter.of_le _)) μ converges
  have nonneg : 0 ≤ ∫ y, g y ∂(μ : Measure X) := by
    have small : Tendsto (fun n : ℕ => (T n)⁻¹ * bound) atTop (𝓝 0) := by
      simpa [T, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const bound
    apply le_of_tendsto_of_tendsto' (small.mono_left (Ultrafilter.of_le _)) (lim_int g)
    intro n
    rw [show seq n = occupation F (T n) (x n) from rfl, occupation_integral F hpath _ _ (pos n)]
    exact mul_le_mul_of_nonneg_left (hx n) (inv_nonneg.mpr (pos n).le)
  exact (hneg μ hinv).not_ge nonneg

/-- If every invariant mean is below c, one common block has time average
strictly below c at every starting point. -/
theorem exists_block_below_mean (F : ℝ → X → X) (hpath : ∀ x, Continuous fun t => F t x)
    (hspace : ∀ t ≥ 0, Continuous (F t))
    (hadd : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    (g : X →ᵇ ℝ) (c : ℝ)
    (hmean : ∀ μ : ProbabilityMeasure X, (∀ t ≥ 0, MeasurePreserving (F t) μ μ) →
      (∫ x, g x ∂(μ : Measure X)) < c) :
    ∃ T > (0:ℝ), ∀ x, (∫ t in (0:ℝ)..T, g (F t x)) < c*T := by
  let f := g - BoundedContinuousFunction.const X c
  have hneg (μ : ProbabilityMeasure X) (hi : ∀ t ≥ 0, MeasurePreserving (F t) μ μ) :
      (∫ x, f x ∂(μ : Measure X)) < 0 := by
    change (∫ x, g x - c ∂(μ : Measure X)) < 0
    rw [integral_sub (g.integrable _) (integrable_const _), integral_const]
    simpa using sub_neg.mpr (hmean μ hi)
  obtain ⟨T, hT, h⟩ := exists_negative_block F hpath hspace hadd f 0 hneg
  refine ⟨T, hT, fun x => ?_⟩
  have hx := h x
  change (∫ t in (0:ℝ)..T, g (F t x) - c) < 0 at hx
  have hi : IntervalIntegrable (fun t => g (F t x)) volume 0 T :=
    (g.continuous.comp (hpath x)).intervalIntegrable ..
  have hc : IntervalIntegrable (fun _ : ℝ => c) volume 0 T := intervalIntegrable_const
  rw [intervalIntegral.integral_sub hi hc, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hx
  linarith

/-- An invariant probability assigns full mass to a closed set when every
point outside it approaches the set under forward iterates. -/
theorem ae_mem_of_orbits_approach (μ : ProbabilityMeasure X) {F : X → X}
    (hf : MeasurePreserving F μ μ) {S : Set X} (hs : IsClosed S)
    (happroach : ∀ x ∉ S, Tendsto (fun n : ℕ => F^[n] x) atTop (𝓝ˢ S)) :
    ∀ᵐ x ∂(μ : Measure X), x ∈ S := by
  filter_upwards [hf.conservative.ae_frequently_mem_of_mem_nhds] with x hx
  by_contra outside
  have cp : MapClusterPt x atTop (fun n : ℕ => F^[n] x) := mapClusterPt_iff_frequently.mpr hx
  have sep := disjoint_nhds_nhdsSet.mpr (show x ∉ closure S by simpa [hs.closure_eq] using outside)
  exact cp.ne (sep.mono_right (happroach x outside)).eq_bot

omit [CompactSpace X] in
/-- A full-measure finite partition into forward-invariant components allows
one to check an upper bound against invariant probabilities one component
at a time. The inequality for a zero-mass component is automatic. -/
theorem mean_le_of_finite_components {ι : Type*} [Fintype ι] (S : ι → Set X)
    (hm : ∀ i, MeasurableSet (S i)) (hd : Pairwise (Disjoint on S))
    (F : ℝ → X → X) (forward : ∀ t ≥ 0, ∀ i, MapsTo (F t) (S i) (S i))
    (g : X →ᵇ ℝ) (c : ℝ)
    (local_bound : ∀ i, ∀ ν : ProbabilityMeasure X,
      (∀ t ≥ 0, MeasurePreserving (F t) ν ν) →
      (∀ᵐ x ∂(ν : Measure X), x ∈ S i) → (∫ x, g x ∂(ν : Measure X)) ≤ c)
    (μ : ProbabilityMeasure X) (inv : ∀ t ≥ 0, MeasurePreserving (F t) μ μ)
    (full : ∀ᵐ x ∂(μ : Measure X), x ∈ ⋃ i, S i) :
    (∫ x, g x ∂(μ : Measure X)) ≤ c := by
  let f := g - BoundedContinuousFunction.const X c
  have piece (i : ι) : (∫ x in S i, f x ∂(μ : Measure X)) ≤ 0 := by
    let w := (μ : Measure X) (S i)
    by_cases hz : w = 0
    · have zero := Measure.restrict_eq_zero.mpr hz
      rw [zero, integral_zero_measure]
    have ht : w ≠ ∞ := measure_ne_top _ _
    let ν : ProbabilityMeasure X :=
      ⟨w⁻¹ • (μ : Measure X).restrict (S i), ⟨by
        simp [Measure.smul_apply, w, ENNReal.inv_mul_cancel hz ht]⟩⟩
    have inside : ∀ᵐ x ∂(ν : Measure X), x ∈ S i := by
      apply (mem_ae_iff_prob_eq_one (hm i)).mpr
      change (w⁻¹ • (μ : Measure X).restrict (S i)) (S i) = 1
      simp [Measure.smul_apply, Measure.restrict_apply (hm i), w, ENNReal.inv_mul_cancel hz ht]
    have keep (t : ℝ) (hp : 0 ≤ t) : MeasurePreserving (F t) ν ν := by
      have eq : S i =ᵐ[(μ : Measure X)] F t ⁻¹' S i :=
        ae_eq_of_subset_of_measure_ge (forward t hp i) ((inv t hp).measure_preimage
          (hm i).nullMeasurableSet).le (hm i).nullMeasurableSet (measure_ne_top _ _)
      have hr := (inv t hp).restrict_preimage (hm i)
      rw [← Measure.restrict_congr_set eq] at hr
      exact hr.smul_measure w⁻¹
    have bound := local_bound i ν keep inside
    have sub : (∫ x, f x ∂(ν : Measure X)) ≤ 0 := by
      change (∫ x, g x - c ∂(ν : Measure X)) ≤ 0
      rw [integral_sub (g.integrable _) (integrable_const _), integral_const]
      simpa using sub_nonpos.mpr bound
    change (∫ x, f x ∂(w⁻¹ • (μ : Measure X).restrict (S i))) ≤ 0 at sub
    rw [integral_smul_measure, smul_eq_mul] at sub
    exact nonpos_of_mul_nonpos_right sub (ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr ht)
      (ENNReal.inv_ne_top.mpr hz))
  have total : (∫ x, f x ∂(μ : Measure X)) ≤ 0 := by
    calc
      _ = ∫ x in ⋃ i, S i, f x ∂(μ : Measure X) := by rw [Measure.restrict_eq_self_of_ae_mem full]
      _ = _ := integral_iUnion_fintype hm hd (fun _ => (f.integrable _).integrableOn)
      _ ≤ 0 := Finset.sum_nonpos (fun i _ => piece i)
  change (∫ x, g x - c ∂(μ : Measure X)) ≤ 0 at total
  rw [integral_sub (g.integrable _) (integrable_const _), integral_const] at total
  exact sub_nonpos.mp (by simpa using total)

/-- If every connecting orbit approaches the union of the resident sets,
the invariant-probability bound on each resident set gives one uniform
finite-time bound on the full compact state space. -/
theorem exists_block_of_resident_bounds {ι : Type*} [Fintype ι] (S : ι → Set X)
    (hs : ∀ i, IsClosed (S i)) (hd : Pairwise (Disjoint on S))
    (F : ℝ → X → X) (hpath : ∀ x, Continuous fun t => F t x)
    (hspace : ∀ t ≥ 0, Continuous (F t))
    (hadd : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    (forward : ∀ t ≥ 0, ∀ i, MapsTo (F t) (S i) (S i))
    (approach : ∀ x ∉ ⋃ i, S i,
      Tendsto (fun n : ℕ => (F 1)^[n] x) atTop (𝓝ˢ (⋃ i, S i)))
    (g : X →ᵇ ℝ) {c d : ℝ} (gap : c < d)
    (local_bound : ∀ i, ∀ ν : ProbabilityMeasure X,
      (∀ t ≥ 0, MeasurePreserving (F t) ν ν) →
      (∀ᵐ x ∂(ν : Measure X), x ∈ S i) → (∫ x, g x ∂(ν : Measure X)) ≤ c) :
    ∃ T > (0:ℝ), ∀ x, (∫ t in (0:ℝ)..T, g (F t x)) < d*T := by
  apply exists_block_below_mean F hpath hspace hadd g d
  intro μ inv
  have full := ae_mem_of_orbits_approach μ (inv 1 zero_le_one) (isClosed_iUnion_of_finite hs) approach
  exact (mean_le_of_finite_components S (fun i => (hs i).measurableSet) hd
    F forward g c local_bound μ inv full).trans_lt gap

end Maths.SixSpeciesClassification.TimeAverage
