import Maths.SixSpeciesClassification.ResidentMeanBridge
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

/-! Resident mean growth with almost-everywhere positive populations.
The compact ambient domain may contain lower-dimensional faces. Smooth
logarithmic regularization avoids both a uniform positive lower bound and
any integrability assumption on the unregularized logarithm. -/
open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction
namespace Maths.SixSpeciesClassification.ResidentMeanAE
noncomputable section

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X]

/-- A positive logarithmic regularization gives a bounded stationary
observable even where the actual population vanishes. -/
theorem regularized_rate_zero (μ : ProbabilityMeasure X) (F : ℝ → X → X)
    (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (hinv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (F t) μ μ)
    (v : X → ℝ) (hv : Continuous v) (hnonneg : ∀ x, 0 ≤ v x) (g : X →ᵇ ℝ)
    (hode : ∀ x, ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (fun s => v (F s x))
      (v (F t x) * g (F t x)) t)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    (∫ x, (v x / (v x + epsilon)) * g x ∂(μ : Measure X)) = 0 := by
  have hpos (x : X) : 0 < v x + epsilon := add_pos_of_nonneg_of_pos (hnonneg x) hepsilon
  let logv : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => Real.log (v x + epsilon),
      (hv.add continuous_const).log (fun x => (hpos x).ne')⟩
  let rate : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => (v x / (v x + epsilon)) * g x,
      (hv.div (hv.add continuous_const) (fun x => (hpos x).ne')).mul g.continuous⟩
  have hzero := ResidentMean.resident_growth_zero μ F hF hinv logv rate h0 (by
    intro x t ht
    change HasDerivAt (fun s => Real.log (v (F s x) + epsilon))
      ((v (F t x) / (v (F t x) + epsilon)) * g (F t x)) t
    convert ((hode x t ht).add_const epsilon).log (hpos (F t x)).ne' using 1
    ring)
  exact hzero

/-- Almost-everywhere residents have zero mean growth. Their abundance may
approach zero on the support; no integrable logarithm is assumed. -/
theorem resident_rate_zero (μ : ProbabilityMeasure X) (F : ℝ → X → X)
    (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (hinv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (F t) μ μ)
    (v : X → ℝ) (hv : Continuous v) (hnonneg : ∀ x, 0 ≤ v x)
    (hpos : ∀ᵐ x ∂(μ : Measure X), 0 < v x) (g : X →ᵇ ℝ)
    (hode : ∀ x, ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (fun s => v (F s x))
      (v (F t x) * g (F t x)) t) : (∫ x, g x ∂(μ : Measure X)) = 0 := by
  let epsilon : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hepsilon (n : ℕ) : 0 < epsilon n := by dsimp [epsilon]; positivity
  have hepsilon_lim : Tendsto epsilon atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let rate : ℕ → X → ℝ := fun n x => (v x / (v x + epsilon n)) * g x
  have hden (n : ℕ) (x : X) : 0 < v x + epsilon n :=
    add_pos_of_nonneg_of_pos (hnonneg x) (hepsilon n)
  have hcontinuous (n : ℕ) : Continuous (rate n) :=
    (hv.div (hv.add continuous_const) (fun x => (hden n x).ne')).mul g.continuous
  have hbound (n : ℕ) : ∀ᵐ x ∂(μ : Measure X), ‖rate n x‖ ≤ ‖g x‖ := by
    apply ae_of_all
    intro x
    have hr0 : 0 ≤ v x / (v x + epsilon n) := div_nonneg (hnonneg x) (hden n x).le
    have hr1 : v x / (v x + epsilon n) ≤ 1 :=
      (div_le_iff₀ (hden n x)).mpr (by linarith only [hepsilon n])
    dsimp [rate]
    rw [abs_mul, abs_of_nonneg hr0]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hr1 (abs_nonneg (g x))
  have hlim : ∀ᵐ x ∂(μ : Measure X), Tendsto (fun n => rate n x) atTop (𝓝 (g x)) := by
    filter_upwards [hpos] with x hx
    have hratio := (tendsto_const_nhds (x := v x)).div
      ((tendsto_const_nhds (x := v x)).add hepsilon_lim) (by simpa using hx.ne')
    simpa [rate, hx.ne'] using hratio.mul_const (g x)
  have hint := tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
    (fun n => (hcontinuous n).aestronglyMeasurable) ((g.integrable _).norm) hbound hlim
  have hzero (n : ℕ) : (∫ x, rate n x ∂(μ : Measure X)) = 0 :=
    regularized_rate_zero μ F hF h0 hinv v hv hnonneg g hode (epsilon n) (hepsilon n)
  simp_rw [hzero] at hint
  exact (tendsto_nhds_unique tendsto_const_nhds hint).symm

variable {ι : Type*} [Fintype ι]
open ResidentMeanBridge

omit [SecondCountableTopology X] [CompactSpace X] [Fintype ι] in
/-- Almost-everywhere strict positivity suffices for positive actual mean
population under a probability measure. -/
theorem mean_positive (μ : ProbabilityMeasure X) (v : ι → X →ᵇ ℝ) (i : ι)
    (hpos : ∀ᵐ x ∂(μ : Measure X), 0 < v i x) : 0 < meanState μ v i := by
  unfold meanState
  apply (integral_pos_iff_support_of_nonneg_ae (hpos.mono (fun _ h => h.le))
    ((v i).integrable _)).mpr
  have hs : Function.support (fun x => v i x) =ᵐ[(μ : Measure X)] univ := by
    filter_upwards [hpos] with x hx
    simp [Function.mem_support, hx.ne']
  rw [measure_congr hs]
  simp

omit [SecondCountableTopology X] [BorelSpace X] [CompactSpace X] [Fintype ι] in
/-- Almost-everywhere absence, rather than absence on the entire compact
ambient set, suffices for a zero mean coordinate. -/
theorem mean_absent (μ : ProbabilityMeasure X) (v : ι → X →ᵇ ℝ) (i : ι)
    (hzero : ∀ᵐ x ∂(μ : Measure X), v i x = 0) : meanState μ v i = 0 := by
  unfold meanState
  rw [integral_congr_ae hzero]
  simp

/-- Affine integration turns the almost-everywhere resident mean-rate
theorem into the actual resident equilibrium equation. -/
theorem resident_equation_at_mean (μ : ProbabilityMeasure X) (F : ℝ → X → X)
    (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (hinv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (F t) μ μ)
    (B : ι → ι → ℝ) (r : ι → ℝ) (v : ι → X →ᵇ ℝ) (i : ι)
    (hnonneg : ∀ x, 0 ≤ v i x) (hpos : ∀ᵐ x ∂(μ : Measure X), 0 < v i x)
    (hode : ∀ x, ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (fun s => v i (F s x))
      (v i (F t x) * affineGrowth B r (fun j => v j (F t x)) i) t) :
    affineGrowth B r (meanState μ v) i = 0 := by
  rw [growth_at_mean]
  apply resident_rate_zero μ F hF h0 hinv (v i) (v i).continuous hnonneg hpos (rateFunction B r v i)
  intro x t ht
  simpa only [rateFunction_apply] using hode x t ht

/-- Positive species speeds remain in the actual ODE and cancel only after
the stationary rate has been integrated. -/
theorem resident_equation_at_mean_with_speeds (μ : ProbabilityMeasure X) (F : ℝ → X → X)
    (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (hinv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (F t) μ μ)
    (B : ι → ι → ℝ) (r speed : ι → ℝ) (v : ι → X →ᵇ ℝ) (i : ι)
    (hspeed : 0 < speed i) (hnonneg : ∀ x, 0 ≤ v i x)
    (hpos : ∀ᵐ x ∂(μ : Measure X), 0 < v i x)
    (hode : ∀ x, ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (fun s => v i (F s x))
      (v i (F t x) * (speed i * affineGrowth B r (fun j => v j (F t x)) i)) t) :
    affineGrowth B r (meanState μ v) i = 0 := by
  have hmean := resident_equation_at_mean μ F hF h0 hinv
    (fun i j => speed i * B i j) (fun i => speed i * r i) v i hnonneg hpos (by
      intro x t ht
      simpa only [growth_row_scale] using hode x t ht)
  rw [growth_row_scale] at hmean
  exact (mul_eq_zero.mp hmean).resolve_left hspeed.ne'

/-- A coordinate-pure invariant probability has an actual physical mean
equilibrium, although its compact support may touch smaller faces. -/
theorem physical_mean_equilibrium_with_speeds (μ : ProbabilityMeasure X) (F : ℝ → X → X)
    (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (hinv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (F t) μ μ)
    (B : ι → ι → ℝ) (r speed : ι → ℝ) (v : ι → X →ᵇ ℝ) (S : ι → Prop)
    (hspeed : ∀ i, S i → 0 < speed i) (hnonneg : ∀ i x, 0 ≤ v i x)
    (hresident : ∀ i, S i → ∀ᵐ x ∂(μ : Measure X), 0 < v i x)
    (habsent : ∀ i, ¬ S i → ∀ᵐ x ∂(μ : Measure X), v i x = 0)
    (hode : ∀ i, S i → ∀ x, ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (fun s => v i (F s x))
      (v i (F t x) * (speed i * affineGrowth B r (fun j => v j (F t x)) i)) t) :
    (∀ i, S i → 0 < meanState μ v i ∧ affineGrowth B r (meanState μ v) i = 0) ∧
    (∀ i, ¬ S i → meanState μ v i = 0) := by
  constructor
  · intro i hi
    exact ⟨mean_positive μ v i (hresident i hi),
      resident_equation_at_mean_with_speeds μ F hF h0 hinv B r speed v i
        (hspeed i hi) (hnonneg i) (hresident i hi) (hode i hi)⟩
  · intro i hi
    exact mean_absent μ v i (habsent i hi)

end
end Maths.SixSpeciesClassification.ResidentMeanAE
