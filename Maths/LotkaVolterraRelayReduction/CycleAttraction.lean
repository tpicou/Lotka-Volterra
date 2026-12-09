import Maths.LotkaVolterraRelayReduction.ResidentEnergy
import Mathlib.Topology.Ultrafilter
import Mathlib.Topology.Compactness.Compact

/-! Compact limit sets for semiorbits and complete orbits.

The same translation argument applies to an omega limit and to an alpha
limit. It constructs synchronized complete trajectories through each limit
point, without assuming backward uniqueness of the ambient semiflow. -/

namespace Maths.LotkaVolterraRelayReduction.CycleAttraction

open Set Filter Topology
open CompactLift ResidentEnergy
noncomputable section

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- Strict forward loss on every interval forces backward divergence. -/
theorem past_divergence (f : ℝ → ℝ) {gap : ℝ} (positive : 0 < gap)
    (drift : ∀ t ≤ 0, f 0 - f t ≤ -gap * (0-t)) : Tendsto f atBot atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_le_atBot (min 0 ((f 0-b)/gap))] with t ht
  have t0 := ht.trans (min_le_left ..)
  have tb := (le_div_iff₀ positive).mp (ht.trans (min_le_right ..))
  linarith [drift t t0]

omit [CompactSpace X] in
/-- At a cluster point, a divergent sum of weighted logarithms
forces some coordinate with a strictly negative exponent to vanish. -/
theorem negative_weight_vanishes {ι : Type*} [Fintype ι] (v : ι → X → ℝ)
    (cv : ∀ i, Continuous (v i)) (w : ι → ℝ) {l : Filter ℝ} (path : ℝ → X)
    (pos : ∀ t i, w i ≠ 0 → 0 < v i (path t))
    (diverge : Tendsto (fun t => ∑ i, w i * Real.log (v i (path t))) l atTop)
    {y : X} (cluster : MapClusterPt y l path) : ∃ i, w i < 0 ∧ v i y = 0 := by
  by_contra! never
  obtain ⟨U,hU,converges⟩ := mapClusterPt_iff_ultrafilter.mp cluster
  have bounded (i : ι) : ∃ C : ℝ, ∀ᶠ t in (U : Filter ℝ), w i * Real.log (v i (path t)) ≤ C := by
    have lim := (cv i).continuousAt.tendsto.comp converges
    rcases lt_trichotomy (w i) 0 with hn | hz | hp
    · have limit := (lim.log (never i hn)).const_mul (w i)
      exact ⟨_,((tendsto_order.mp limit).2 _ (lt_add_one _)).mono (fun _ ht => ht.le)⟩
    · exact ⟨0,by simp [hz]⟩
    · refine ⟨w i * (v i y+1),?_⟩
      filter_upwards [(tendsto_order.mp lim).2 _ (lt_add_one _)] with t ht
      apply mul_le_mul_of_nonneg_left _ hp.le
      exact (Real.log_le_sub_one_of_pos (pos t i hp.ne')).trans (by dsimp [Function.comp_def] at ht; linarith)
  choose C hC using bounded
  obtain ⟨t,ht,hi⟩ := ((Filter.eventually_all.mpr hC).and
    ((diverge.mono_left hU).eventually_gt_atTop (∑ i, C i))).exists
  exact hi.not_ge (Finset.sum_le_sum (fun i _ => ht i))

/-- Every cluster point lies on a complete trajectory inside the cluster set.
Forward-time flow identities need hold only eventually on the original curve,
so a forward semiorbit suffices when the filter is `atTop`. -/
theorem complete_in_limit (F : ℝ → X → X) (cont : ∀ s ≥ 0, Continuous (F s))
    (x : ℝ → X) (l : Filter ℝ) (shift : ∀ a : ℝ, Tendsto (fun t : ℝ => t+a) l l)
    (law : ∀ s ≥ 0, ∀ᶠ t : ℝ in l, x (t+s) = F s (x t))
    {y : X} (hy : MapClusterPt y l x) :
    ∃ path : ℝ → X, path 0 = y ∧ (∀ t, MapClusterPt (path t) l x) ∧
      (∀ t, ∀ s ≥ 0, path (t+s) = F s (path t)) := by
  obtain ⟨U,hU,h0⟩ := mapClusterPt_iff_ultrafilter.mp hy
  let path (a : ℝ) := (U.map (fun t => x (t+a))).lim
  have lim (a : ℝ) : Tendsto (fun t => x (t+a)) (U : Filter ℝ) (𝓝 (path a)) :=
    (U.map (fun t => x (t+a))).le_nhds_lim
  refine ⟨path,tendsto_nhds_unique (lim 0) (by simpa using h0),
    fun t => MapClusterPt.of_comp ((shift t).mono_left hU) (lim t).mapClusterPt,?_⟩
  intro t s hs
  have along := ((shift t).mono_left hU).eventually (law s hs)
  apply tendsto_nhds_unique (lim (t+s))
  apply (((cont s hs).continuousAt.tendsto).comp (lim t)).congr'
  filter_upwards [along] with a h
  simpa [Function.comp_def,add_assoc] using h.symm

/-- A compact-flow criterion for convergence to a resident equilibrium.
Every cluster point satisfies the resident inequalities, and the slow/fast
observable evolves by the original system. -/
theorem resident_limit (F : ℝ → X → X) (cont : ∀ s ≥ 0, Continuous (F s))
    (P : X → Slow × Fast) (cp : Continuous P) (x : ℝ → X) (l : Filter ℝ)
    (shift : ∀ a : ℝ, Tendsto (fun t : ℝ => t+a) l l)
    (law : ∀ s ≥ 0, ∀ᶠ t : ℝ in l, x (t+s) = F s (x t))
    (p : Slow) (hp : ∀ i, 0 ≤ p i) (stationary : ∀ i, p i * reduced p i = 0)
    (speed : ℝ) (hs : 10^26 ≤ speed)
    (dx : ∀ y t, 0 < t → ∀ i, HasDerivAt (fun s => (P (F s y)).1 i)
      (slowField (P (F t y)).1 ((P (F t y)).2-h (P (F t y)).1) i) t)
    (dz : ∀ y t, 0 < t → ∀ j, HasDerivAt (fun s => (P (F s y)).2 j)
      (fastField speed (P (F t y)).2 ((P (F t y)).2-h (P (F t y)).1) j) t)
    (region : ∀ y, MapClusterPt y l x → ResidentBox p (P y)) :
    Tendsto (P ∘ x) l (𝓝 (p,h p)) := by
  let D := {y | MapClusterPt y l x}
  have closed : IsClosed D := isClosed_setOfPred_clusterPt
  let K := P '' D
  have compact : IsCompact K := closed.isCompact.image cp
  have only : ∀ q ∈ K, q = (p,h p) := by
    apply compact_resident_eq compact p hp stationary speed hs
    · rintro _ ⟨y,hy,rfl⟩
      exact region y hy
    · rintro _ ⟨y,hy,rfl⟩
      obtain ⟨path, py, inD, travels⟩ := complete_in_limit F cont x l shift law hy
      let back := path (-1)
      let curve := fun t : ℝ => P (F (t+1) back)
      have agree (t : ℝ) (ht : -1 ≤ t) : P (path t) = curve t := by
        have mov := travels (-1) (t+1) (by linarith)
        have eq : -1+(t+1) = t := by ring
        rw [eq] at mov
        exact congrArg P mov
      refine ⟨fun t => (curve t).1,fun t => (curve t).2,?_,?_,?_,?_⟩
      · simpa [py] using (agree 0 (by norm_num)).symm
      · filter_upwards [eventually_gt_nhds (show (-1:ℝ) < 0 by norm_num)] with t ht
        exact ⟨path t,inD t,agree t ht.le⟩
      · intro i
        have deriv := (dx back (0+1) (by norm_num) i).comp (0:ℝ) ((hasDerivAt_id (0:ℝ)).add_const 1)
        simpa [Function.comp_def,curve] using deriv
      · intro j
        have deriv := (dz back (0+1) (by norm_num) j).comp (0:ℝ) ((hasDerivAt_id (0:ℝ)).add_const 1)
        simpa [Function.comp_def,curve] using deriv
  apply (isCompact_univ.image cp).tendsto_nhds_of_unique_mapClusterPt
    (Filter.Eventually.of_forall (fun t => ⟨x t,Set.mem_univ _,rfl⟩))
  intro q _ hq
  obtain ⟨U,hU,converges⟩ := mapClusterPt_iff_ultrafilter.mp hq
  let y := (U.map x).lim
  have lim : Tendsto x (U : Filter ℝ) (𝓝 y) := (U.map x).le_nhds_lim
  obtain rfl : P y = q := tendsto_nhds_unique (cp.continuousAt.tendsto.comp lim) converges
  exact only _ ⟨y,lim.mapClusterPt.mono hU,rfl⟩

/-- Boundary-product convergence implies convergence to the set of all
complete boundary orbits in a compact protected domain. -/
theorem attraction_to_complete_boundary (F : ℝ → X → X) (cont : ∀ s ≥ 0, Continuous (F s))
    (V : X → ℝ) (cv : Continuous V) (x : ℝ → X)
    (law : ∀ s ≥ 0, ∀ᶠ t : ℝ in atTop, x (t+s) = F s (x t))
    (vanish : Tendsto (V ∘ x) atTop (𝓝 0)) (C : Set X)
    (classify : ∀ path : ℝ → X, (∀ t, V (path t) = 0) →
      (∀ t, ∀ s ≥ 0, path (t+s) = F s (path t)) → path 0 ∈ C) :
    Tendsto x atTop (𝓝ˢ C) := by
  apply isCompact_univ.tendsto_nhdsSet_of_mapClusterPt (Filter.Eventually.of_forall (fun _ => trivial))
  intro y _ hy
  obtain ⟨path,hy0,inD,travels⟩ := complete_in_limit F cont x atTop
    (fun a => tendsto_atTop_add_const_right atTop a tendsto_id) law hy
  rw [← hy0]
  apply classify path _ travels
  intro t
  obtain ⟨U, hu, point⟩ := mapClusterPt_iff_ultrafilter.mp (inD t)
  exact tendsto_nhds_unique (cv.continuousAt.tendsto.comp point) (vanish.mono_left hu)

end
end Maths.LotkaVolterraRelayReduction.CycleAttraction
