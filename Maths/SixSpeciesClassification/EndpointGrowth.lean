import Maths.SixSpeciesClassification.InvariantAverage
import Maths.SixSpeciesClassification.TerminalTrap
import Maths.SixSpeciesClassification.Farkas
import Maths.SixSpeciesClassification.PrincipalGrowth
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Occupation measures along returns of a population trajectory

The same limiting probability has nonpositive growth for every coordinate
and exactly zero growth for every species present at the selected return point.
The mixture can depend on the return point.
-/

namespace Maths.SixSpeciesClassification.EndpointGrowth

open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction Matrix

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The initial states of the segments may vary. Their log abundances must be
sublinear in segment length, as can be arranged by choosing sufficiently late returns. -/
theorem exists_segment_measure {ι : Type*}
    (F : ℝ → X → X) (hpath : ∀ x, Continuous fun t => F t x)
    (hspace : ∀ t ≥ 0, Continuous (F t))
    (hadd : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    (x : ℕ → X) (u : X) (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (grows : Tendsto T atTop atTop)
    (returns : Tendsto (fun n => F (T n) (x n)) atTop (𝓝 u))
    (v g : ι → X →ᵇ ℝ) (init : ∀ i n, 0 < v i (F 0 (x n)))
    (small : ∀ i, Tendsto (fun n => (T n)⁻¹ * Real.log (v i (F 0 (x n)))) atTop (𝓝 0))
    (ode : ∀ i n t, 0 < t → HasDerivAt (fun s => v i (F s (x n)))
      (v i (F t (x n)) * g i (F t (x n))) t) :
    ∃ μ : ProbabilityMeasure X, (∀ s ≥ 0, MeasurePreserving (F s) μ μ) ∧
      Tendsto (fun n => TimeAverage.occupation F (T n) (x n)) (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 μ) ∧
      ∀ i, (∫ y, g i y ∂(μ : Measure X)) ≤ 0 ∧
        (0 < v i u → (∫ y, g i y ∂(μ : Measure X)) = 0) := by
  let seq (n : ℕ) := TimeAverage.occupation F (T n) (x n)
  let l := Ultrafilter.of (atTop : Filter ℕ)
  let μ := (l.map seq).lim
  have hlim : Tendsto seq l (𝓝 μ) := (l.map seq).le_nhds_lim
  have hT' := grows.mono_left (Ultrafilter.of_le (atTop : Filter ℕ))
  refine ⟨μ, TimeAverage.occupation_limit_invariant F hpath hspace hadd
    x T hT hT' μ hlim, hlim, ?_⟩
  intro i
  have hi := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim (g i)
  have evolution (n : ℕ) := TerminalTrap.coordinate_evolution
    (fun t => v i (F t (x n))) (fun t => g i (F t (x n)))
    ((v i).continuous.comp (hpath (x n))) ((g i).continuous.comp (hpath (x n))) (hT n).le
    (fun t ht => ode i n t ht.1)
  have scaled (n : ℕ) : (∫ y, g i y ∂(seq n : Measure X)) =
      (T n)⁻¹ * (Real.log (v i (F (T n) (x n))) - Real.log (v i (F 0 (x n)))) := by
    rw [show seq n = TimeAverage.occupation F (T n) (x n) from rfl,
      TimeAverage.occupation_integral F hpath _ _ (hT n), evolution n,
      Real.log_mul (init i n).ne' (Real.exp_ne_zero _), Real.log_exp]
    ring
  have inv : Tendsto (fun n => (T n)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hT'
  have initial := (small i).mono_left (Ultrafilter.of_le (atTop : Filter ℕ))
  constructor
  · have zero : Tendsto (fun n => (T n)⁻¹ * (‖v i‖ - Real.log (v i (F 0 (x n))))) l (𝓝 0) := by
      simpa only [mul_sub, zero_mul, sub_zero] using (inv.mul_const ‖v i‖).sub initial
    apply le_of_tendsto_of_tendsto' hi zero
    intro n
    rw [scaled n]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (hT n).le)
    apply sub_le_sub_right
    have hpos : 0 < v i (F (T n) (x n)) := evolution n ▸ mul_pos (init i n) (Real.exp_pos _)
    calc
      Real.log (v i (F (T n) (x n))) ≤ v i (F (T n) (x n)) - 1 := Real.log_le_sub_one_of_pos hpos
      _ ≤ ‖v i‖ := by
        have b := (v i).norm_coe_le_norm (F (T n) (x n))
        rw [Real.norm_of_nonneg hpos.le] at b
        linarith
  · intro present
    have arrival := ((v i).continuous.continuousAt.tendsto.comp returns).mono_left
      (Ultrafilter.of_le (atTop : Filter ℕ))
    have loglim := (Real.continuousAt_log present.ne').tendsto.comp arrival
    have total := (inv.mul loglim).sub initial
    apply tendsto_nhds_unique hi
    apply Tendsto.congr' (Eventually.of_forall (fun n => (scaled n).symm))
    simpa only [Function.comp_apply, mul_sub, zero_mul, sub_zero] using total

/-- Along any time sequence tending to infinity for which the state converges,
one invariant occupation limit satisfies all the return-point constraints. -/
theorem exists_return_measure {ι : Type*}
    (F : ℝ → X → X) (hpath : ∀ x, Continuous fun t => F t x)
    (hspace : ∀ t ≥ 0, Continuous (F t))
    (hadd : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    (x u : X) (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (grows : Tendsto T atTop atTop)
    (returns : Tendsto (fun n => F (T n) x) atTop (𝓝 u))
    (v g : ι → X →ᵇ ℝ) (init : ∀ i, 0 < v i (F 0 x))
    (ode : ∀ i t, 0 < t → HasDerivAt (fun s => v i (F s x))
      (v i (F t x) * g i (F t x)) t) :
    ∃ μ : ProbabilityMeasure X, (∀ s ≥ 0, MeasurePreserving (F s) μ μ) ∧
      Tendsto (fun n => TimeAverage.occupation F (T n) x) (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 μ) ∧
      ∀ i, (∫ y, g i y ∂(μ : Measure X)) ≤ 0 ∧
        (0 < v i u → (∫ y, g i y ∂(μ : Measure X)) = 0) := by
  apply exists_segment_measure F hpath hspace hadd (fun _ => x) u T hT grows returns v g
    (fun i _ => init i) _ (fun i _ t ht => ode i t ht)
  intro i
  simpa using (tendsto_inv_atTop_zero.comp grows).mul_const (Real.log (v i (F 0 x)))

omit [CompactSpace X] in
/-- A limit of occupation probabilities puts full mass on the zero set of
a nonnegative observable if the whole segment lies in a shrinking sublevel set. -/
theorem occupation_ae_zero {ι : Type*} {l : Filter ι} [NeBot l]
    (F : ℝ → X → X) (hpath : ∀ x, Continuous fun t => F t x)
    (x : ι → X) (T ε : ι → ℝ) (hT : ∀ n, 0 < T n) (small : Tendsto ε l (𝓝 0))
    (b : X →ᵇ ℝ) (nonneg : ∀ y, 0 ≤ b y)
    (near : ∀ n t, t ∈ Icc 0 (T n) → b (F t (x n)) ≤ ε n)
    (μ : ProbabilityMeasure X)
    (lim : Tendsto (fun n => TimeAverage.occupation F (T n) (x n)) l (𝓝 μ)) :
    ∀ᵐ y ∂(μ : Measure X), b y = 0 := by
  apply (integral_eq_zero_iff_of_nonneg nonneg (b.integrable _)).mp
  apply le_antisymm _ (integral_nonneg nonneg)
  apply le_of_tendsto_of_tendsto' (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp lim b) small
  intro n
  rw [TimeAverage.occupation_integral F hpath _ _ (hT n)]
  have h := intervalIntegral.integral_mono_on (μ := volume) (hT n).le
    ((b.continuous.comp (hpath (x n))).intervalIntegrable _ _) intervalIntegrable_const (near n)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  calc
    _ ≤ (T n)⁻¹ * (T n * ε n) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (hT n).le)
    _ = ε n := by rw [← mul_assoc, inv_mul_cancel₀ (hT n).ne', one_mul]

/-- A nontrivial mean deficit with nonpositive growth forces an overshoot in
a coordinate with negative growth. A coordinate present at the return has zero
growth, so the overshooting species must be absent from that return. -/
theorem equal_mean_or_overshoot {n : ℕ}
    (M : PrincipalGrowth.Square n) (hp : PrincipalGrowth.PrincipalPositive n M)
    (z y g : Fin n → ℝ) (resident : Finset (Fin n))
    (means : g = M *ᵥ (z-y)) (nonpos : ∀ i, g i ≤ 0)
    (returns : ∀ i ∈ resident, g i = 0) :
    y = z ∨ ∃ i ∉ resident, z i < y i ∧ g i < 0 := by
  by_cases same : y = z
  · exact Or.inl same
  right
  obtain ⟨i, hi⟩ := PrincipalGrowth.sign_of_nonzero M hp (z-y) (sub_ne_zero.mpr (Ne.symm same))
  rw [← means, Pi.sub_apply] at hi
  have neg : g i < 0 := lt_of_le_of_ne (nonpos i) (fun he => by simp [he] at hi)
  refine ⟨i, fun mem => neg.ne (returns i mem), ?_, neg⟩
  by_contra! other
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr other) neg.le)) hi

/-- Equality on the returning coordinates permits signed dual weights there.
A strict weighted column contradicts a mixture on its positive support. -/
theorem no_return_mixture {I K : Type*} [Fintype I] [Fintype K]
    (resident : Set I) (G : I → K → ℝ) (p : I → ℝ) (w : K → ℝ)
    (hw : ∀ k, 0 < w k) (hp : ∀ i ∉ resident, 0 ≤ p i)
    (upper : ∀ i, ∑ k, G i k * w k ≤ 0)
    (zero : ∀ i ∈ resident, ∑ k, G i k * w k = 0)
    (sep : ∀ k, 0 ≤ ∑ i, p i * G i k)
    (strict : ∃ k, 0 < ∑ i, p i * G i k) : False := by
  classical
  have hrow (i : I) : p i * (∑ k, G i k * w k) ≤ 0 := by
    by_cases hi : i ∈ resident
    · simp [zero i hi]
    · exact mul_nonpos_of_nonneg_of_nonpos (hp i hi) (upper i)
  have balance : (∑ i, p i * ∑ k, G i k * w k) = ∑ k, (∑ i, p i * G i k) * w k := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  obtain ⟨k, hk⟩ := strict
  have hpos := Finset.sum_pos' (s := Finset.univ)
    (fun j _ => mul_nonneg (sep j) (hw j).le) ⟨k, Finset.mem_univ _, mul_pos hk (hw k)⟩
  rw [← balance] at hpos
  exact (not_lt_of_ge (Finset.sum_nonpos (fun i _ => hrow i))) hpos

end Maths.SixSpeciesClassification.EndpointGrowth
