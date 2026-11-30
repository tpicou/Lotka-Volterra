import Maths.SixSpeciesClassification.ResidentMeanAE
import Maths.SixSpeciesClassification.InvariantSupportPartition
import Maths.SixSpeciesClassification.PopulationSupport

/-! Finite decomposition into physical mean equilibria on exact supports.
All conditional measures live on the original compact ambient domain, even
when a support cell is not closed. The population ODE supplies exact support
invariance; no ergodic decomposition or uniform resident lower bound is used.
Constructing a suitable ambient compact flow and applying a permanence
criterion remain separate. -/
open MeasureTheory Set
open scoped BoundedContinuousFunction
namespace Maths.SixSpeciesClassification.InvariantPhysicalMeans
noncomputable section
open ResidentMeanBridge InvariantSupportPartition

variable {ι X : Type*} [Fintype ι] [DecidableEq ι]
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

def supportPartition (v : ι → X →ᵇ ℝ) : Partition X (Finset ι) where
  cell := PopulationSupport.cell (fun i x => v i x)
  measurable := PopulationSupport.measurable_cell _ (fun i => (v i).continuous.measurable)
  disjoint := fun _ _ h => PopulationSupport.cells_disjoint _ h
  covers := PopulationSupport.cells_cover _

def weight (μ : ProbabilityMeasure X) (v : ι → X →ᵇ ℝ) (S : Finset ι) : ℝ :=
  ((μ : Measure X) ((supportPartition v).cell S)).toReal

def faceMean (μ : ProbabilityMeasure X) (v : ι → X →ᵇ ℝ) (S : Finset ι) (i : ι) : ℝ :=
  ∫ x, v i x ∂component (μ : Measure X) (supportPartition v) S

theorem weight_nonnegative (μ : ProbabilityMeasure X) (v : ι → X →ᵇ ℝ) (S : Finset ι) :
    0 ≤ weight μ v S := ENNReal.toReal_nonneg

theorem weights_sum_one (μ : ProbabilityMeasure X) (v : ι → X →ᵇ ℝ) :
    ∑ S, weight μ v S = 1 := sum_real_mass_one (μ : Measure X) (supportPartition v)

theorem mean_reconstruction (μ : ProbabilityMeasure X) (v : ι → X →ᵇ ℝ) (i : ι) :
    meanState μ v i = ∑ S, weight μ v S * faceMean μ v S i :=
  integral_reconstruction (μ : Measure X) (supportPartition v) ((v i).integrable _)

theorem growth_reconstruction (μ : ProbabilityMeasure X) (v : ι → X →ᵇ ℝ)
    (B : ι → ι → ℝ) (r : ι → ℝ) (i : ι) :
    (∫ x, affineGrowth B r (fun j => v j x) i ∂(μ : Measure X)) =
      ∑ S, weight μ v S * affineGrowth B r (faceMean μ v S) i := by
  have hmean : meanState μ v = fun j => ∑ S, weight μ v S * faceMean μ v S j := by
    funext j
    exact mean_reconstruction μ v j
  have hg := growth_at_mean μ B r v i
  simp only [rateFunction_apply] at hg
  rw [← hg, hmean]
  exact growth_at_finite_mean B r (weight μ v) (faceMean μ v) (weights_sum_one μ v) i

theorem actual_rate_reconstruction (μ : ProbabilityMeasure X) (v : ι → X →ᵇ ℝ)
    (B : ι → ι → ℝ) (r speed : ι → ℝ) (i : ι) :
    (∫ x, speed i * affineGrowth B r (fun j => v j x) i ∂(μ : Measure X)) =
      ∑ S, weight μ v S * (speed i * affineGrowth B r (faceMean μ v S) i) := by
  rw [integral_const_mul, growth_reconstruction, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  ring

theorem full_weight_zero_of_boundary (μ : ProbabilityMeasure X) (v : ι → X →ᵇ ℝ)
    (hboundary : ∀ᵐ x ∂(μ : Measure X), ∃ i, v i x = 0) :
    weight μ v Finset.univ = 0 := by
  have hz : (μ : Measure X) ((supportPartition v).cell Finset.univ) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hboundary] with x hx
    obtain ⟨i, hi⟩ := hx
    intro hs
    have hp := (hs i).mp (Finset.mem_univ i)
    exact hp.ne' hi
  simp [weight, hz]

theorem component_invariant (μ : ProbabilityMeasure X) (v : ι → X →ᵇ ℝ)
    (F : ℝ → X → X) (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (hinv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (F t) μ μ)
    (g : ι → X →ᵇ ℝ)
    (hode : ∀ i x, ∀ t ∈ Ioo (0:ℝ) 1,
      HasDerivAt (fun s => v i (F s x)) (v i (F t x) * g i (F t x)) t)
    (S : Finset ι) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    MeasurePreserving (F t) (component (μ : Measure X) (supportPartition v) S)
      (component (μ : Measure X) (supportPartition v) S) := by
  apply component_preserving (μ : Measure X) (supportPartition v) (hinv t ht) S
  exact PopulationSupport.cell_preimage F hF h0 (fun i x => v i x) (fun i x => g i x)
    (fun i => (v i).continuous) (fun i => (g i).continuous) hode S t ht

variable [SecondCountableTopology X] [CompactSpace X]

/-- Every positive-mass support component yields an actual physical mean
equilibrium, even if its measure support meets smaller population faces. -/
theorem physical_face_mean (μ : ProbabilityMeasure X) (v : ι → X →ᵇ ℝ)
    (F : ℝ → X → X) (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (hinv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (F t) μ μ)
    (B : ι → ι → ℝ) (r speed : ι → ℝ) (hspeed : ∀ i, 0 < speed i)
    (hnonneg : ∀ i x, 0 ≤ v i x)
    (hode : ∀ i x, ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (fun s => v i (F s x))
      (v i (F t x) * (speed i * affineGrowth B r (fun j => v j (F t x)) i)) t)
    (S : Finset ι) (hS : 0 < weight μ v S) :
    (∀ i ∈ S, 0 < faceMean μ v S i ∧ affineGrowth B r (faceMean μ v S) i = 0) ∧
      (∀ i ∉ S, faceMean μ v S i = 0) := by
  have hm : 0 < (μ : Measure X) ((supportPartition v).cell S) :=
    (real_mass_pos_iff (μ : Measure X) (supportPartition v) S).mp hS
  let ν := cellProbability (μ : Measure X) (supportPartition v) S hm
  have hinv' : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (F t) ν ν := by
    intro t ht
    exact component_invariant μ v F hF h0 hinv
      (fun i => speed i • rateFunction B r v i) (by
        intro i x u hu
        simpa only [BoundedContinuousFunction.smul_apply, smul_eq_mul, rateFunction_apply] using
          hode i x u hu) S t ht
  have hp : ∀ i, i ∈ S → ∀ᵐ x ∂(ν : Measure X), 0 < v i x := by
    intro i hi
    exact component_ae_of_forall (μ : Measure X) (supportPartition v) (fun x hx => (hx i).mp hi)
  have ha : ∀ i, i ∉ S → ∀ᵐ x ∂(ν : Measure X), v i x = 0 := by
    intro i hi
    apply component_ae_of_forall (μ : Measure X) (supportPartition v)
    intro x hx
    exact (PopulationSupport.population_on_cell (fun i x => v i x) hnonneg hx i).2 hi
  exact ResidentMeanAE.physical_mean_equilibrium_with_speeds ν F hF h0 hinv'
    B r speed v (fun i => i ∈ S) (fun i _ => hspeed i) hnonneg hp ha
    (fun i _ => hode i)

/-- A finite mixture of actual physical mean equilibria reconstructs every
actual growth integral. Zero-mass cells impose no physicality condition. -/
theorem finite_physical_mean_decomposition (μ : ProbabilityMeasure X) (v : ι → X →ᵇ ℝ)
    (F : ℝ → X → X) (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (hinv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (F t) μ μ)
    (B : ι → ι → ℝ) (r speed : ι → ℝ) (hspeed : ∀ i, 0 < speed i)
    (hnonneg : ∀ i x, 0 ≤ v i x)
    (hode : ∀ i x, ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (fun s => v i (F s x))
      (v i (F t x) * (speed i * affineGrowth B r (fun j => v j (F t x)) i)) t) :
    (∀ S, 0 ≤ weight μ v S) ∧ (∑ S, weight μ v S = 1) ∧
      (∀ S, 0 < weight μ v S →
        (∀ i ∈ S, 0 < faceMean μ v S i ∧ affineGrowth B r (faceMean μ v S) i = 0) ∧
        (∀ i ∉ S, faceMean μ v S i = 0)) ∧
      (∀ i, (∫ x, speed i * affineGrowth B r (fun j => v j x) i ∂(μ : Measure X)) =
        ∑ S, weight μ v S * (speed i * affineGrowth B r (faceMean μ v S) i)) := by
  exact ⟨weight_nonnegative μ v, weights_sum_one μ v,
    physical_face_mean μ v F hF h0 hinv B r speed hspeed hnonneg hode,
    actual_rate_reconstruction μ v B r speed⟩

end
end Maths.SixSpeciesClassification.InvariantPhysicalMeans
