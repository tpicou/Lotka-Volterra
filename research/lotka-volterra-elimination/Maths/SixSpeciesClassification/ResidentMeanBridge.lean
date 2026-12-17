import Maths.SixSpeciesClassification.ResidentMean
import Mathlib.Tactic.Ring

/-! Invariant resident populations produce actual physical mean equilibria.
The invariant compact resident setting is explicit: this module does not claim
that every boundary invariant measure has already been placed in that setting.
Finite normalized averaging preserves affine growth exactly. -/
open MeasureTheory Set
open scoped BoundedContinuousFunction
namespace Maths.SixSpeciesClassification.ResidentMeanBridge
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The actual affine per-capita growth law, with arbitrary intrinsic vector. -/
def affineGrowth (B : ι → ι → ℝ) (r z : ι → ℝ) (i : ι) : ℝ :=
  r i + ∑ j, B i j * z j

/-- The mean of coordinate populations under an invariant probability. -/
def meanState {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    (μ : ProbabilityMeasure X) (v : ι → X →ᵇ ℝ) (i : ι) : ℝ :=
  ∫ x, v i x ∂(μ : Measure X)

def rateFunction {X : Type*} [TopologicalSpace X]
    (B : ι → ι → ℝ) (r : ι → ℝ) (v : ι → X →ᵇ ℝ) (i : ι) : X →ᵇ ℝ :=
  BoundedContinuousFunction.const X (r i) + ∑ j, (B i j) • v j

@[simp] theorem rateFunction_apply {X : Type*} [TopologicalSpace X]
    (B : ι → ι → ℝ) (r : ι → ℝ) (v : ι → X →ᵇ ℝ) (i : ι) (x : X) :
    rateFunction B r v i x = affineGrowth B r (fun j => v j x) i := by
  simp [rateFunction, affineGrowth]

omit [Fintype ι] in
/-- Strict positivity everywhere on the actual resident set implies a strictly
positive mean; no representative equilibrium is postulated. -/
theorem mean_positive {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : ProbabilityMeasure X) (v : ι → X →ᵇ ℝ) (i : ι)
    (hpos : ∀ x, 0 < v i x) : 0 < meanState μ v i := by
  unfold meanState
  apply (integral_pos_iff_support_of_nonneg (fun x => (hpos x).le) ((v i).integrable _)).mpr
  have hs : Function.support (fun x => v i x) = univ := by
    ext x
    simp only [Function.mem_support, mem_univ, iff_true]
    exact ne_of_gt (hpos x)
  rw [hs]
  simp

omit [Fintype ι] in
/-- A species identically absent from the set is absent from its mean. -/
theorem mean_absent {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : ProbabilityMeasure X) (v : ι → X →ᵇ ℝ) (i : ι)
    (hzero : ∀ x, v i x = 0) : meanState μ v i = 0 := by
  unfold meanState
  simp_rw [hzero]
  simp

/-- Affine growth at the actual mean equals its average growth. -/
theorem growth_at_mean {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ProbabilityMeasure X) (B : ι → ι → ℝ) (r : ι → ℝ)
    (v : ι → X →ᵇ ℝ) (i : ι) :
    affineGrowth B r (meanState μ v) i = ∫ x, rateFunction B r v i x ∂(μ : Measure X) := by
  simp only [rateFunction_apply, affineGrowth, meanState]
  exact (ResidentMean.affine_growth_mean μ (r i) (B i) v).symm

/-- The population ODE on an invariant compact resident set gives the actual
resident equation for its mean vector. -/
theorem resident_equation_at_mean {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (μ : ProbabilityMeasure X) (F : ℝ → X → X)
    (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (hinv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (F t) μ μ)
    (B : ι → ι → ℝ) (r : ι → ℝ) (v : ι → X →ᵇ ℝ) (i : ι)
    (hpos : ∀ x, 0 < v i x)
    (hode : ∀ x, ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (fun s => v i (F s x))
      (v i (F t x) * affineGrowth B r (fun j => v j (F t x)) i) t) :
    affineGrowth B r (meanState μ v) i = 0 := by
  rw [growth_at_mean]
  apply ResidentMean.resident_rate_zero μ F hF h0 hinv (v i) (v i).continuous hpos
    (rateFunction B r v i)
  intro x t ht
  simpa only [rateFunction_apply] using hode x t ht

/-- The mean is a physical face equilibrium: positive on exactly the supplied
residents, zero off the face, and with all resident growth equations zero. -/
theorem physical_mean_equilibrium {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (μ : ProbabilityMeasure X) (F : ℝ → X → X)
    (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (hinv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (F t) μ μ)
    (B : ι → ι → ℝ) (r : ι → ℝ) (v : ι → X →ᵇ ℝ) (S : ι → Prop)
    (hresident : ∀ i, S i → ∀ x, 0 < v i x)
    (habsent : ∀ i, ¬ S i → ∀ x, v i x = 0)
    (hode : ∀ i, S i → ∀ x, ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (fun s => v i (F s x))
      (v i (F t x) * affineGrowth B r (fun j => v j (F t x)) i) t) :
    (∀ i, S i → 0 < meanState μ v i ∧ affineGrowth B r (meanState μ v) i = 0) ∧
    (∀ i, ¬ S i → meanState μ v i = 0) := by
  constructor
  · intro i hi
    exact ⟨mean_positive μ v i (hresident i hi),
      resident_equation_at_mean μ F hF h0 hinv B r v i (hresident i hi) (hode i hi)⟩
  · intro i hi
    exact mean_absent μ v i (habsent i hi)

/-- Scaling a growth row scales its actual affine rate by exactly that factor. -/
theorem growth_row_scale (B : ι → ι → ℝ) (r z speed : ι → ℝ) (i : ι) :
    affineGrowth (fun i j => speed i*B i j) (fun i => speed i*r i) z i =
      speed i*affineGrowth B r z i := by
  simp [affineGrowth, Finset.mul_sum, mul_add, mul_assoc]

/-- Species-dependent positive speeds are retained in the ODE. They cancel
only after the invariant resident growth has been integrated. -/
theorem resident_equation_at_mean_with_speeds
    {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (μ : ProbabilityMeasure X) (F : ℝ → X → X)
    (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (hinv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (F t) μ μ)
    (B : ι → ι → ℝ) (r speed : ι → ℝ) (v : ι → X →ᵇ ℝ) (i : ι)
    (hspeed : 0 < speed i) (hpos : ∀ x, 0 < v i x)
    (hode : ∀ x, ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (fun s => v i (F s x))
      (v i (F t x)*(speed i*affineGrowth B r (fun j => v j (F t x)) i)) t) :
    affineGrowth B r (meanState μ v) i = 0 := by
  have hmean := resident_equation_at_mean μ F hF h0 hinv
    (fun i j => speed i*B i j) (fun i => speed i*r i) v i hpos (by
      intro x t ht
      simpa only [growth_row_scale] using hode x t ht)
  rw [growth_row_scale] at hmean
  exact (mul_eq_zero.mp hmean).resolve_left hspeed.ne'

/-- The physical mean-face theorem for the actual normalized ODE with its
positive row speeds. This makes no unit-speed trajectory equivalence claim. -/
theorem physical_mean_equilibrium_with_speeds
    {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (μ : ProbabilityMeasure X) (F : ℝ → X → X)
    (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (hinv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (F t) μ μ)
    (B : ι → ι → ℝ) (r speed : ι → ℝ) (v : ι → X →ᵇ ℝ) (S : ι → Prop)
    (hspeed : ∀ i, S i → 0 < speed i)
    (hresident : ∀ i, S i → ∀ x, 0 < v i x)
    (habsent : ∀ i, ¬ S i → ∀ x, v i x = 0)
    (hode : ∀ i, S i → ∀ x, ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (fun s => v i (F s x))
      (v i (F t x)*(speed i*affineGrowth B r (fun j => v j (F t x)) i)) t) :
    (∀ i, S i → 0 < meanState μ v i ∧ affineGrowth B r (meanState μ v) i = 0) ∧
    (∀ i, ¬ S i → meanState μ v i = 0) := by
  constructor
  · intro i hi
    exact ⟨mean_positive μ v i (hresident i hi),
      resident_equation_at_mean_with_speeds μ F hF h0 hinv B r speed v i
        (hspeed i hi) (hresident i hi) (hode i hi)⟩
  · intro i hi
    exact mean_absent μ v i (habsent i hi)

/-- Finite normalized mixtures preserve the same affine growth law, including
zero weights. Nonnegativity is unnecessary for this algebraic identity. -/
theorem growth_at_finite_mean (B : ι → ι → ℝ) (r : ι → ℝ)
    (w : κ → ℝ) (z : κ → ι → ℝ) (hw : ∑ k, w k = 1) (i : ι) :
    affineGrowth B r (fun j => ∑ k, w k * z k j) i =
      ∑ k, w k * affineGrowth B r (z k) i := by
  unfold affineGrowth
  simp_rw [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hw, one_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro j hj
  ring

end
end Maths.SixSpeciesClassification.ResidentMeanBridge
