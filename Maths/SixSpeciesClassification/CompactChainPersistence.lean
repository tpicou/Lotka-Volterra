import Maths.SixSpeciesClassification.BoundaryChainMeasure
import Maths.SixSpeciesClassification.CompactPersistence

/-! A local chain-component growth condition implies actual uniform persistence.
The Profile A finite resident-graph proof must discharge that condition separately. -/
namespace Maths.SixSpeciesClassification.CompactChainPersistence
open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped BoundedContinuousFunction
noncomputable section
variable {X ι : Type*} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [Fintype ι]

def ExcludesSaturation (F : ℝ → X → X) (V : X → ℝ) (g : ι → X →ᵇ ℝ) : Prop :=
  ∀ K : NonemptyCompacts X,
    CompactChainLimits.InternallyChainTransitive (F 1) (K : Set X) →
    F 1 '' (K : Set X) = (K : Set X) → (K : Set X) ⊆ {x | V x = 0} →
    ∀ μ : ProbabilityMeasure X, (∀ t ≥ 0, MeasurePreserving (F t) μ μ) →
      (∀ᵐ y ∂(μ : Measure X), y ∈ CompactFlowHull.hull F 1 (K : Set X)) →
      (∀ i, (∫ y, g i y ∂(μ : Measure X)) ≤ 0) → False

theorem weak_persistence (F : ℝ → X → X) (hF : Continuous (Function.uncurry F))
    (h0 : ∀ x, F 0 x = x)
    (hadd : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    (v g : ι → X →ᵇ ℝ)
    (ode : ∀ i x t, 0 < t → HasDerivAt (fun s => v i (F s x))
      (v i (F t x) * g i (F t x)) t)
    (V : X → ℝ) (hV : Continuous V) (nonneg : ∀ x, 0 ≤ V x)
    (initial : ∀ x, 0 < V x → ∀ i, 0 < v i x)
    (exclude : ExcludesSaturation F V g) :
    ∃ d > (0:ℝ), ∀ x, 0 < V x → ∃ t ≥ (0:ℝ), d < V (F t x) := by
  classical
  by_contra! failure
  let ε (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hbad (n : ℕ) : ∃ x : X, 0 < V x ∧ ∀ t ≥ (0:ℝ), V (F t x) ≤ ε n :=
    failure (ε n) (hε n)
  choose z hz hstay using hbad
  have positive (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (i : ι) : 0 < v i (F t (z n)) := by
    have hpath : Continuous (fun s => F s (z n)) :=
      hF.comp (continuous_id.prodMk continuous_const)
    have hevolve := TerminalTrap.coordinate_evolution
      (fun s => v i (F s (z n))) (fun s => g i (F s (z n)))
      ((v i).continuous.comp hpath) ((g i).continuous.comp hpath)
      ht (fun s hs => ode i (z n) s hs.1)
    rw [hevolve,h0]
    exact mul_pos (initial (z n) (hz n) i) (Real.exp_pos _)
  obtain ⟨K,hchain,hinv,hboundary,μ,hμ,hcarry,hgrowth⟩ :=
    BoundaryChainMeasure.exists_localized_measure F hF h0 hadd v g ode V hV nonneg
      z ε tendsto_one_div_add_atTop_nhds_zero_nat positive hstay
  exact exclude K hchain hinv hboundary μ hμ hcarry hgrowth

/-- Local exclusion on actual chain limits, plus a proved scalar multiplier,
gives one uniform eventual positive lower bound for every positive orbit. -/
theorem flow_persistence (F : ℝ → X → X) (hF : Continuous (Function.uncurry F))
    (h0 : ∀ x, F 0 x = x)
    (hadd : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    (v g : ι → X →ᵇ ℝ)
    (ode : ∀ i x t, 0 < t → HasDerivAt (fun s => v i (F s x))
      (v i (F t x) * g i (F t x)) t)
    (V : X → ℝ) (hV : Continuous V) (nonneg : ∀ x, 0 ≤ V x)
    (initial : ∀ x, 0 < V x → ∀ i, 0 < v i x) (G : X →ᵇ ℝ)
    (evolve : ∀ t ≥ 0, ∀ x, V (F t x) =
      V x * Real.exp (∫ s in (0:ℝ)..t, G (F s x)))
    (exclude : ExcludesSaturation F V g) :
    ∃ η > (0:ℝ), ∀ x, 0 < V x → ∀ᶠ t : ℝ in atTop, η ≤ V (F t x) := by
  obtain ⟨d,hd,hweak⟩ := weak_persistence F hF h0 hadd v g ode V hV nonneg initial exclude
  let m := Real.exp (-‖G‖)
  have hm : 0 < m := Real.exp_pos _
  have hm1 : m ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (norm_nonneg G))
  apply CompactPersistence.flow_persistence_of_weak F hF h0 hadd V hV hd hm hm1 _ hweak
  intro x s hs
  rw [evolve s hs.1]
  have hbound := BoundaryRepulsion.orbit_integral_lower F
    (fun x => hF.comp (continuous_id.prodMk continuous_const)) G x hs.1 hs.2
  have hexp : m ≤ Real.exp (∫ t in (0:ℝ)..s, G (F t x)) := by
    apply Real.exp_le_exp.mpr
    simpa only [mul_one] using hbound
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hexp (nonneg x)

end
end Maths.SixSpeciesClassification.CompactChainPersistence
