import Maths.SixSpeciesClassification.CompactOrbitLimits
import Maths.SixSpeciesClassification.CompactFlowHull

/-! Whole forward segments near the continuous hull of a sampled chain limit. -/
namespace Maths.SixSpeciesClassification.CompactFlowNeighborhoods
open Set Filter Function Topology TopologicalSpace
noncomputable section
variable {X : Type*} [MetricSpace X] [CompactSpace X]

def unitInterval : NonemptyCompacts ℝ :=
  ⟨⟨Icc 0 1,isCompact_Icc⟩,nonempty_Icc.mpr zero_le_one⟩

def hull (F : ℝ → X → X) (hF : Continuous (Function.uncurry F))
    (K : NonemptyCompacts X) : NonemptyCompacts X :=
  (unitInterval ×ˢ K).map (Function.uncurry F) hF

omit [CompactSpace X] in
theorem coe_hull (F : ℝ → X → X) (hF : Continuous (Function.uncurry F))
    (K : NonemptyCompacts X) :
    (hull F hF K : Set X) = CompactFlowHull.hull F 1 (K : Set X) := by
  simp only [hull,NonemptyCompacts.coe_map,NonemptyCompacts.coe_prod,image_uncurry_prod]
  rfl

omit [CompactSpace X] in
theorem continuous_hull (F : ℝ → X → X) (hF : Continuous (Function.uncurry F)) :
    Continuous (hull F hF) :=
  hF.nonemptyCompacts_map.comp
    (NonemptyCompacts.continuous_prod.comp (continuous_const.prodMk continuous_id))

theorem omega_hull_attracts (F : ℝ → X → X)
    (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (hadd : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    (z : X) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, Metric.infDist (F t z)
      (hull F hF (CompactOrbitLimits.omega (F 1) z) : Set X) < ε := by
  let K := CompactOrbitLimits.omega (F 1) z
  let H := hull F hF K
  change ∀ᶠ t : ℝ in atTop, F t z ∈ {y | Metric.infDist y (H : Set X) < ε}
  apply CompactFlowHull.attracts F hF hadd zero_lt_one K.isCompact z
  · intro O hO hKO
    have hevent := eventually_mapsTo_of_isOpen_of_omegaLimit_subset
      (atTop : Filter ℕ) (fun n : ℕ => (F 1)^[n]) {z} hO hKO
    filter_upwards [hevent] with n hn
    simpa only [CompactFlowHull.iterate_step F h0 hadd zero_le_one] using hn (mem_singleton z)
  · exact isOpen_lt (Metric.continuous_infDist_pt _) continuous_const
  · intro y hy
    have hyH : y ∈ (H : Set X) := by rwa [coe_hull]
    change Metric.infDist y (H : Set X) < ε
    simpa only [Metric.infDist_zero_of_mem hyH] using hε

/-- Select actual nonnegative time shifts so every point of every future
segment approaches the same compact continuous hull. -/
theorem exists_shifts_near_limit (F : ℝ → X → X)
    (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (hadd : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    (z : ℕ → X) (K : NonemptyCompacts X)
    (hlim : Tendsto (fun n => CompactOrbitLimits.omega (F 1) (z n)) atTop (𝓝 K)) :
    ∃ a e : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ n t, 0 ≤ t → Metric.infDist (F t (F (a n) (z n)))
        (hull F hF K : Set X) ≤ e n := by
  classical
  let A n := hull F hF (CompactOrbitLimits.omega (F 1) (z n))
  let H := hull F hF K
  let ε (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
  have positive (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have tails (n : ℕ) : ∃ a : ℝ, 0 ≤ a ∧
      ∀ t ≥ 0, Metric.infDist (F t (F a (z n))) (A n : Set X) < ε n := by
    obtain ⟨b,hb⟩ := eventually_atTop.mp
      (omega_hull_attracts F hF h0 hadd (z n) (ε n) (positive n))
    refine ⟨max 0 b,le_max_left _ _,fun t ht => ?_⟩
    rw [hadd t ht _ (le_max_left _ _)]
    exact hb _ (by linarith [le_max_right (0:ℝ) b])
  choose a ha hnear using tails
  refine ⟨a,fun n => ε n + dist (A n) H,ha,?_,?_⟩
  · have heps : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hA : Tendsto A atTop (𝓝 H) :=
      (continuous_hull F hF).continuousAt.tendsto.comp hlim
    simpa only [dist_self,add_zero] using heps.add (hA.dist (tendsto_const_nhds (x := H)))
  · intro n t ht
    have finite := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (A n).nonempty H.nonempty (A n).isCompact.isBounded H.isCompact.isBounded
    exact (Metric.infDist_le_infDist_add_hausdorffDist finite).trans
      (add_le_add (hnear n t ht).le le_rfl)

end
end Maths.SixSpeciesClassification.CompactFlowNeighborhoods
