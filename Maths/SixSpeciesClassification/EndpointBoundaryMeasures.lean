import Maths.SixSpeciesClassification.BoundaryChainMeasure

/-! Choosing the endpoint after the boundary chain limit has been fixed.
Each endpoint may require a different invariant probability. -/
namespace Maths.SixSpeciesClassification.EndpointBoundaryMeasures
open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped BoundedContinuousFunction
noncomputable section
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
/-- Choose arbitrarily late visits to a specified point of the Hausdorff
limit of the sampled omega-limit sets. The starting shifts may be unbounded. -/
private theorem late_visits (F : ℝ → X → X) (h0 : ∀ x, F 0 x = x)
    (hadd : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    (z : ℕ → X) (K : NonemptyCompacts X)
    (conv : Tendsto (fun n => CompactOrbitLimits.omega (F 1) (z n)) atTop (𝓝 K))
    {u : X} (hu : u ∈ K) (a L : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (hl : ∀ n, 0 < L n) :
    ∃ T : ℕ → ℝ, (∀ n, L n ≤ T n) ∧
      Tendsto (fun n => F (T n) (F (a n) (z n))) atTop (𝓝 u) := by
  classical
  let O n := CompactOrbitLimits.omega (F 1) (z n)
  choose w hw distw using fun n => (O n).isCompact.exists_infDist_eq_dist (O n).nonempty u
  let ε (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
  have eps (n) : 0 < ε n := by dsimp [ε]; positivity
  have visits (n : ℕ) : ∃ k : ℕ, a n + L n ≤ k ∧ dist (((F 1)^[k]) (z n)) (w n) < ε n := by
    have hc := (mem_omegaLimit_singleton_iff_mapClusterPt atTop (fun k : ℕ => (F 1)^[k])
      (z n) (w n)).mp (hw n)
    obtain ⟨φ, mono, hit⟩ := hc.tendsto_subseq
    have near := (Metric.tendsto_nhds.mp hit) _ (eps n)
    have late := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp mono.tendsto_atTop).eventually
      (eventually_ge_atTop (a n+L n))
    obtain ⟨j,hj,hclose⟩ := (late.and near).exists
    exact ⟨φ j,hj,hclose⟩
  choose k after close using visits
  refine ⟨fun n => (k n:ℝ)-a n, fun n => by linarith [after n], ?_⟩
  have dst : Tendsto (fun n => ε n + dist K (O n)) atTop (𝓝 0) := by
    have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [dist_self,add_zero] using he.add ((tendsto_const_nhds (x := K)).dist conv)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ dst
  intro n
  have sampled : ((F 1)^[k n]) (z n) = F (k n) (z n) := by
    rw [CompactFlowHull.iterate_step F h0 hadd zero_le_one,mul_one]
  rw [hadd _ (by linarith [after n, hl n]) _ (ha n), add_sub_cancel, ← sampled]
  have fin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    K.nonempty (O n).nonempty K.isCompact.isBounded (O n).isCompact.isBounded
  have dw : dist (w n) u ≤ dist K (O n) := by
    rw [dist_comm, ← distw n]
    exact Metric.infDist_le_hausdorffDist_of_mem hu fin
  exact (dist_triangle _ (w n) _).trans (add_le_add (close n).le dw)

/-- The same sampled boundary chain limit supplies a return measure for
each of its points. Each measure satisfies all row bounds simultaneously. -/
theorem of_small_orbits {ι : Type*} [Fintype ι]
    (F : ℝ → X → X) (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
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
      ∀ u ∈ K, ∃ μ : ProbabilityMeasure X,
        (∀ t ≥ 0, MeasurePreserving (F t) μ μ) ∧
        (∀ᵐ y ∂(μ : Measure X), y ∈ CompactFlowHull.hull F 1 (K : Set X)) ∧
        ∀ i, (∫ y, g i y ∂(μ : Measure X)) ≤ 0 ∧
          (0 < v i u → (∫ y, g i y ∂(μ : Measure X)) = 0) := by
  have space (t : ℝ) : Continuous (F t) := hF.comp (continuous_const.prodMk continuous_id)
  have path (x : X) : Continuous (fun t => F t x) := hF.comp (continuous_id.prodMk continuous_const)
  obtain ⟨K,φ,_,lim,chain,invar,bound⟩ := CompactOrbitLimits.exists_boundary_limit_of_orbits
    (F 1) (space 1) V hV nonneg z ε small (fun n k => by
      rw [CompactFlowHull.iterate_step F h0 hadd zero_le_one,mul_one]
      exact near n k (Nat.cast_nonneg k))
  obtain ⟨a,e,ha,he,tail⟩ := CompactFlowNeighborhoods.exists_shifts_near_limit
    F hF h0 hadd (fun n => z (φ n)) K lim
  let x n := F (a n) (z (φ n))
  let logs i n := Real.log (v i (F 0 (x n)))
  obtain ⟨L,hL,grow,normalized⟩ := SegmentLengths.exists_lengths logs
  refine ⟨K,chain,invar,bound,fun u hu => ?_⟩
  obtain ⟨T,late,returns⟩ := late_visits F h0 hadd _ K lim hu a L ha hL
  have hT n := (hL n).trans_le (late n)
  have smallLog (i) : Tendsto (fun n => (T n)⁻¹ * logs i n) atTop (𝓝 0) := by
    have base := normalized i
    rw [tendsto_zero_iff_abs_tendsto_zero] at base ⊢
    apply squeeze_zero (fun _ => abs_nonneg _) _ base
    intro n
    simp only [Function.comp_apply, abs_mul, abs_inv, abs_of_pos (hT n), abs_of_pos (hL n)]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (hL n) (late n)) (abs_nonneg _)
  obtain ⟨μ,inv,occ,growth⟩ := EndpointGrowth.exists_segment_measure F path (fun t _ => space t)
    hadd x u T hT (tendsto_atTop_mono late grow) returns v g
    (fun i n => by rw [h0]; exact positive (φ n) (a n) (ha n) i) smallLog (fun i n => ode i (x n))
  let H := CompactFlowNeighborhoods.hull F hF K
  let b : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun y => Metric.infDist y (H : Set X),Metric.continuous_infDist_pt _⟩
  have ae := EndpointGrowth.occupation_ae_zero F path x T e hT
    (he.mono_left (Ultrafilter.of_le (atTop : Filter ℕ))) b (fun _ => Metric.infDist_nonneg)
    (fun n t ht => tail n t ht.1) μ occ
  refine ⟨μ,inv,?_,growth⟩
  filter_upwards [ae] with y hy
  have mem := (Metric.mem_closure_iff_infDist_zero H.nonempty).mpr hy
  rw [H.isCompact.isClosed.closure_eq] at mem
  rwa [CompactFlowNeighborhoods.coe_hull] at mem

end
end Maths.SixSpeciesClassification.EndpointBoundaryMeasures
