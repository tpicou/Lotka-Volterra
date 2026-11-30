import Maths.SixSpeciesClassification.CompactFlowNeighborhoods
import Maths.SixSpeciesClassification.SegmentLengths
import Maths.SixSpeciesClassification.EndpointGrowth

/-! A saturated invariant probability localized at the continuous flow hull
of one actual compact boundary chain limit. No resident coverage is assumed. -/
namespace Maths.SixSpeciesClassification.BoundaryChainMeasure
open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped BoundedContinuousFunction
noncomputable section
variable {X : Type*} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

theorem exists_localized_measure {ι : Type*} [Fintype ι]
    (F : ℝ → X → X) (hF : Continuous (Function.uncurry F))
    (h0 : ∀ x, F 0 x = x)
    (hadd : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    (v g : ι → X →ᵇ ℝ)
    (ode : ∀ i x t, 0 < t → HasDerivAt (fun s => v i (F s x))
      (v i (F t x) * g i (F t x)) t)
    (V : X → ℝ) (hV : Continuous V) (nonneg : ∀ x, 0 ≤ V x)
    (z : ℕ → X) (ε : ℕ → ℝ) (small : Tendsto ε atTop (𝓝 0))
    (positive : ∀ n t, 0 ≤ t → ∀ i, 0 < v i (F t (z n)))
    (near : ∀ n t, 0 ≤ t → V (F t (z n)) ≤ ε n) :
    ∃ K : NonemptyCompacts X,
      CompactChainLimits.InternallyChainTransitive (F 1) (K : Set X) ∧
      F 1 '' (K : Set X) = (K : Set X) ∧ (K : Set X) ⊆ {x | V x = 0} ∧
      ∃ μ : ProbabilityMeasure X,
        (∀ t ≥ 0, MeasurePreserving (F t) μ μ) ∧
        (∀ᵐ y ∂(μ : Measure X), y ∈ CompactFlowHull.hull F 1 (K : Set X)) ∧
        ∀ i, (∫ y, g i y ∂(μ : Measure X)) ≤ 0 := by
  have hspace (t : ℝ) : Continuous (F t) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have hpath (x : X) : Continuous (fun t => F t x) :=
    hF.comp (continuous_id.prodMk continuous_const)
  have sampled (n k : ℕ) : V ((F 1)^[k] (z n)) ≤ ε n := by
    rw [CompactFlowHull.iterate_step F h0 hadd zero_le_one,mul_one]
    exact near n k (Nat.cast_nonneg k)
  obtain ⟨K,φ,hφ,hlim,hchain,hinv,hboundary⟩ :=
    CompactOrbitLimits.exists_boundary_limit_of_orbits (F 1) (hspace 1)
      V hV nonneg z ε small sampled
  obtain ⟨a,e,ha,he,hnear⟩ := CompactFlowNeighborhoods.exists_shifts_near_limit
    F hF h0 hadd (fun n => z (φ n)) K hlim
  let x (n : ℕ) := F (a n) (z (φ n))
  have init (i : ι) (n : ℕ) : 0 < v i (F 0 (x n)) := by
    rw [h0]
    exact positive (φ n) (a n) (ha n) i
  obtain ⟨T,hT,hgrow,hlogs⟩ := SegmentLengths.exists_lengths
    (fun i n => Real.log (v i (F 0 (x n))))
  obtain ⟨u,ψ,hψ,hreturns⟩ := CompactSpace.tendsto_subseq (fun n => F (T n) (x n))
  obtain ⟨μ,hμ,hocc,hgrowth⟩ := EndpointGrowth.exists_segment_measure
    F hpath (fun t _ => hspace t) hadd (x ∘ ψ) u (T ∘ ψ)
    (fun n => hT (ψ n)) (hgrow.comp hψ.tendsto_atTop) hreturns v g
    (fun i n => init i (ψ n)) (fun i => (hlogs i).comp hψ.tendsto_atTop)
    (fun i n t ht => ode i (x (ψ n)) t ht)
  let H := CompactFlowNeighborhoods.hull F hF K
  let b : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun y => Metric.infDist y (H : Set X),Metric.continuous_infDist_pt _⟩
  have hae := EndpointGrowth.occupation_ae_zero F hpath (x ∘ ψ) (T ∘ ψ) (e ∘ ψ)
    (fun n => hT (ψ n))
    ((he.comp hψ.tendsto_atTop).mono_left (Ultrafilter.of_le (atTop : Filter ℕ))) b
    (fun y => Metric.infDist_nonneg)
    (fun n t ht => hnear (ψ n) t ht.1) μ hocc
  refine ⟨K,hchain,hinv,hboundary,μ,hμ,?_,fun i => (hgrowth i).1⟩
  filter_upwards [hae] with y hy
  have hmem : y ∈ closure (H : Set X) :=
    (Metric.mem_closure_iff_infDist_zero H.nonempty).mpr hy
  rw [H.isCompact.isClosed.closure_eq] at hmem
  rwa [CompactFlowNeighborhoods.coe_hull] at hmem

end
end Maths.SixSpeciesClassification.BoundaryChainMeasure
