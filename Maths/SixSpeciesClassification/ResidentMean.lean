import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! Resident logarithmic growth has mean zero under an invariant probability. -/
open MeasureTheory Set
open scoped BoundedContinuousFunction
namespace Maths.SixSpeciesClassification.ResidentMean

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- If the derivative of the resident log abundance is its per-capita growth,
integrating over an invariant measure gives zero mean growth. -/
theorem resident_growth_zero (μ : ProbabilityMeasure X) (F : ℝ → X → X)
    (hF : Continuous (Function.uncurry F))
    (hinv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (F t) μ μ)
    (logx g : X →ᵇ ℝ) (h0 : ∀ x, F 0 x = x)
    (hderiv : ∀ x, ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (fun s => logx (F s x)) (g (F t x)) t) :
    (∫ x, g x ∂(μ : Measure X)) = 0 := by
  have invariant (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (b : X →ᵇ ℝ) :
      (∫ x, b (F t x) ∂(μ : Measure X)) = ∫ x, b x ∂(μ : Measure X) := by
    rw [← integral_map (hinv t ht).measurable.aemeasurable b.continuous.aestronglyMeasurable,
      (hinv t ht).map_eq]
  have intg : Integrable (Function.uncurry fun t x => g (F t x))
      ((volume.restrict (uIoc (0:ℝ) 1)).prod (μ : Measure X)) := by
    let _ : IsFiniteMeasure (volume.restrict (uIoc (0:ℝ) 1)) := ⟨by simp [Real.volume_Ioc]⟩
    exact Integrable.of_bound (g.continuous.comp hF).aestronglyMeasurable ‖g‖
      (ae_of_all _ fun y => g.norm_coe_le_norm _)
  have point (x : X) : (∫ t in (0:ℝ)..1, g (F t x)) = logx (F 1 x) - logx x := by
    calc
      _ = logx (F 1 x) - logx (F 0 x) := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
          (f := fun t => logx (F t x))
        · exact (logx.continuous.comp (hF.comp (continuous_id.prodMk continuous_const))).continuousOn
        · exact hderiv x
        · exact (g.continuous.comp (hF.comp (continuous_id.prodMk continuous_const))).intervalIntegrable ..
      _ = _ := by rw [h0]
  have atOne := hinv 1 ⟨zero_le_one,le_rfl⟩
  have intlog : Integrable (fun x => logx (F 1 x)) (μ : Measure X) :=
    Integrable.of_bound (logx.continuous.measurable.comp atOne.measurable).aestronglyMeasurable ‖logx‖
      (ae_of_all _ fun x => logx.norm_coe_le_norm _)
  have sumzero : (∫ x, (logx (F 1 x) - logx x) ∂(μ : Measure X)) = 0 := by
    rw [integral_sub intlog (logx.integrable _),
      invariant 1 ⟨zero_le_one,le_rfl⟩, sub_self]
  have eq := intervalIntegral_integral_swap intg
  simp_rw [point] at eq
  rw [sumzero] at eq
  have fixed : (∫ t in (0:ℝ)..1, ∫ x, g (F t x) ∂(μ : Measure X)) =
      ∫ t in (0:ℝ)..1, (∫ x, g x ∂(μ : Measure X)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact invariant t (by simpa [uIcc_of_le zero_le_one] using ht) g
  rw [fixed] at eq
  simpa using eq

/-- On a compact resident set, strictly positive abundance and the population
equation supply the logarithm and its per-capita derivative. -/
theorem resident_rate_zero [CompactSpace X] (μ : ProbabilityMeasure X) (F : ℝ → X → X)
    (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (hinv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (F t) μ μ)
    (v : X → ℝ) (hv : Continuous v) (hpos : ∀ x, 0 < v x) (g : X →ᵇ ℝ)
    (hode : ∀ x, ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (fun s => v (F s x))
      (v (F t x) * g (F t x)) t) : (∫ x, g x ∂(μ : Measure X)) = 0 := by
  let l : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => Real.log (v x), hv.log (fun x => (hpos x).ne')⟩
  apply resident_growth_zero μ F hF hinv l g h0
  intro x t ht
  change HasDerivAt (fun s => Real.log (v (F s x))) (g (F t x)) t
  convert (hode x t ht).log (hpos _).ne' using 1
  field_simp [(hpos _).ne']

omit [SecondCountableTopology X] in
/-- The mean of an affine per-capita rate is its value at the mean densities.
Together with resident_growth_zero this gives the resident equilibrium equations. -/
theorem affine_growth_mean {ι : Type*} [Fintype ι] (μ : ProbabilityMeasure X)
    (r : ℝ) (a : ι → ℝ) (v : ι → X →ᵇ ℝ) :
    (∫ x, (r + ∑ i, a i * v i x) ∂(μ : Measure X)) =
      r + ∑ i, a i * (∫ x, v i x ∂(μ : Measure X)) := by
  have hv (i : ι) : Integrable (fun x => a i * v i x) (μ : Measure X) :=
    ((v i).integrable _).const_mul _
  rw [integral_add (integrable_const _) (integrable_finsetSum Finset.univ (fun i _ => hv i)),
    integral_finsetSum _ (fun i _ => hv i)]
  simp [integral_const_mul]

end Maths.SixSpeciesClassification.ResidentMean
