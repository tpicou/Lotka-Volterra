import Maths.SixSpeciesClassification.CompactInvariantModel
import Maths.SixSpeciesClassification.CompactOrbitLimits
import Maths.SixSpeciesClassification.CompactChainInverse
import Maths.SixSpeciesClassification.CompactChainImage
import Maths.SixSpeciesClassification.CompletePathSamples
import Maths.SixSpeciesClassification.CompletePathApproach

/-! Constructed compact past/future sample limits for an actual complete
box trajectory. No limit-set, recurrence, or endpoint premise is supplied. -/
namespace Maths.SixSpeciesClassification.CompleteOrbitLimitPackage
open Set Filter Function Topology TopologicalSpace
open CompactChainLimits
noncomputable section

structure Data {X : Type*} [MetricSpace X] (F : ℝ → X → X) (p : ℝ → X) where
  past : Set X
  future : Set X
  compact_past : IsCompact past
  compact_future : IsCompact future
  nonempty_past : past.Nonempty
  nonempty_future : future.Nonempty
  past_invariant : F 1 '' past = past
  future_invariant : F 1 '' future = future
  past_chain : InternallyChainTransitive (F 1) past
  future_chain : InternallyChainTransitive (F 1) future
  past_subset : past ⊆ closure (range p)
  future_subset : future ⊆ closure (range p)
  past_returns : ∀ y ∈ past, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    Tendsto (fun n => p (-(φ n:ℝ))) atTop (𝓝 y)
  future_returns : ∀ y ∈ future, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    Tendsto (fun n => p (φ n:ℝ)) atTop (𝓝 y)
  past_sampled_approach : Tendsto (fun n : ℕ => p (-(n:ℝ))) atTop (𝓝ˢ past)
  future_sampled_approach : Tendsto (fun n : ℕ => p (n:ℝ)) atTop (𝓝ˢ future)
  past_hull_compact : IsCompact (CompactFlowHull.hull F 1 past)
  future_hull_compact : IsCompact (CompactFlowHull.hull F 1 future)
  past_hull_invariant : ∀ t ≥ 0,
    F t '' CompactFlowHull.hull F 1 past = CompactFlowHull.hull F 1 past
  future_hull_invariant : ∀ t ≥ 0,
    F t '' CompactFlowHull.hull F 1 future = CompactFlowHull.hull F 1 future
  past_approach : Tendsto p atBot (𝓝ˢ (CompactFlowHull.hull F 1 past))
  future_approach : Tendsto p atTop (𝓝ˢ (CompactFlowHull.hull F 1 future))

private theorem image_invariant {X Y : Type*} (f : X → X) (g : Y → Y) (v : X → Y)
    (commutes : ∀ x, v (f x) = g (v x)) (Q : Set X) (invariant : f '' Q = Q) :
    g '' (v '' Q) = v '' Q := by
  apply Subset.antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨f x,?_,commutes x⟩
    rw [← invariant]
    exact ⟨x,hx,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    have hx' : x ∈ f '' Q := by rwa [invariant]
    obtain ⟨y,hy,rfl⟩ := hx'
    exact ⟨v y,⟨y,hy,rfl⟩,(commutes y).symm⟩

private theorem mapped_omega_approach {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [TopologicalSpace Y] (f : X → X) (x : X) (v : X → Y) (hv : Continuous v) :
    Tendsto (fun n => v (f^[n] x)) atTop (𝓝ˢ (v '' (CompactOrbitLimits.omega f x : Set X))) := by
  apply CompletePathApproach.tendsto_nhdsSet_of_open
  intro O hO hQO
  have he := eventually_mapsTo_of_isOpen_of_omegaLimit_subset atTop
    (fun n : ℕ => f^[n]) ({x} : Set X) (hO.preimage hv)
    (fun y hy => hQO ⟨y,hy,rfl⟩)
  filter_upwards [he] with n hn
  exact hn (mem_singleton x)

private theorem omega_returns {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : X → X) (x y : X) (hy : y ∈ (CompactOrbitLimits.omega f x : Set X)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => f^[φ n] x) atTop (𝓝 y) :=
  ((mem_omegaLimit_singleton_iff_mapClusterPt atTop (fun n : ℕ => f^[n]) x y).mp hy).tendsto_subseq

/-- Every complete trajectory of a smooth compact box model has actual
past and future sample-limit packages, including real-time hull approach. -/
theorem exists_data (f : CompactBoxFlow.State → CompactBoxFlow.State)
    (hf : ContDiff ℝ 1 f) (U : CompactBoxFlow.State) (model : CompactBoxFlow.Model f U)
    (p : ℝ → CompactBoxFlow.Box U)
    (complete : ∀ t s, 0 ≤ s → model.flow s (p t) = p (t+s)) :
    Nonempty (Data model.flow p) := by
  let H := closure (range p)
  have hH : IsCompact H := isClosed_closure.isCompact
  have invariant (t : ℝ) (ht : 0 ≤ t) : model.flow t '' H = H :=
    CompactChainImage.complete_orbit_closure_invariant model.flow
      (fun t _ => model.continuous.comp (continuous_const.prodMk continuous_id)) p complete t ht
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH
  obtain ⟨e,represents⟩ := CompactInvariantModel.model_restricted_homeomorph
    f hf U model H hH 1 zero_le_one (invariant 1 zero_le_one)
  let x : H := ⟨p 0,subset_closure (mem_range_self 0)⟩
  let Qp : Set H := CompactOrbitLimits.omega e x
  let Qm : Set H := CompactOrbitLimits.omega e.symm x
  let Ap : Set (CompactBoxFlow.Box U) := Subtype.val '' Qp
  let Am : Set (CompactBoxFlow.Box U) := Subtype.val '' Qm
  have hQp : IsCompact Qp := (CompactOrbitLimits.omega e x).isCompact
  have hQm : IsCompact Qm := (CompactOrbitLimits.omega e.symm x).isCompact
  have hAp : IsCompact Ap := hQp.image continuous_subtype_val
  have hAm : IsCompact Am := hQm.image continuous_subtype_val
  have sampled (n : ℕ) := CompletePathSamples.model_samples f hf U model H e represents p complete x rfl n
  have hQpi : e '' Qp = Qp := CompactOrbitLimits.omega_image_eq e e.continuous x
  have hQmi : e '' Qm = Qm := by
    have reverse : e.symm '' Qm = Qm := CompactOrbitLimits.omega_image_eq e.symm e.symm.continuous x
    apply Subset.antisymm
    · rintro _ ⟨y,hy,rfl⟩
      rw [← reverse] at hy
      obtain ⟨z,hz,rfl⟩ := hy
      simpa only [e.apply_symm_apply] using hz
    · intro y hy
      have hm : e.symm y ∈ Qm := by
        rw [← reverse]
        exact ⟨y,hy,rfl⟩
      exact ⟨e.symm y,hm,e.apply_symm_apply y⟩
  have hApi : model.flow 1 '' Ap = Ap := image_invariant e (model.flow 1)
    Subtype.val represents Qp hQpi
  have hAmi : model.flow 1 '' Am = Am := image_invariant e (model.flow 1)
    Subtype.val represents Qm hQmi
  have hQpc : InternallyChainTransitive e Qp := omega_internal_chain_transitive e e.continuous x
  have hQmc : InternallyChainTransitive e Qm :=
    CompactChainInverse.inverse_internal_chain_transitive e.symm e e.continuous
      e.apply_symm_apply Qm (omega_internal_chain_transitive e.symm e.symm.continuous x)
  have hApc := CompactChainImage.isometric_image e (model.flow 1) Subtype.val
    (isometry_subtype_coe) represents Qp hQpc
  have hAmc := CompactChainImage.isometric_image e (model.flow 1) Subtype.val
    (isometry_subtype_coe) represents Qm hQmc
  have approachp : Tendsto (fun n : ℕ => p (n:ℝ)) atTop (𝓝ˢ Ap) := by
    simpa only [fun n => (sampled n).1] using
      mapped_omega_approach e x Subtype.val continuous_subtype_val
  have approachm : Tendsto (fun n : ℕ => p (-(n:ℝ))) atTop (𝓝ˢ Am) := by
    simpa only [fun n => (sampled n).2] using
      mapped_omega_approach e.symm x Subtype.val continuous_subtype_val
  have hullp := CompactFlowHull.compact model.flow model.continuous 1 hAp
  have hullm := CompactFlowHull.compact model.flow model.continuous 1 hAm
  have keepHullp := CompactFlowHull.forward_invariant model.flow model.zero model.add
    zero_lt_one hApi
  have keepHullm := CompactFlowHull.forward_invariant model.flow model.zero model.add
    zero_lt_one hAmi
  have subHullp : Ap ⊆ CompactFlowHull.hull model.flow 1 Ap := by
    intro z hz
    exact ⟨0,⟨le_rfl,zero_le_one⟩,z,hz,model.zero z⟩
  have subHullm : Am ⊆ CompactFlowHull.hull model.flow 1 Am := by
    intro z hz
    exact ⟨0,⟨le_rfl,zero_le_one⟩,z,hz,model.zero z⟩
  have hullApproachp : Tendsto (fun n : ℕ => p (n:ℝ)) atTop
      (𝓝ˢ (CompactFlowHull.hull model.flow 1 Ap)) :=
    approachp.mono_right (nhdsSet_mono subHullp)
  have hullApproachm : Tendsto (fun n : ℕ => p (-(n:ℝ))) atTop
      (𝓝ˢ (CompactFlowHull.hull model.flow 1 Am)) :=
    approachm.mono_right (nhdsSet_mono subHullm)
  refine ⟨{
    past := Am
    future := Ap
    compact_past := hAm
    compact_future := hAp
    nonempty_past := (CompactOrbitLimits.omega e.symm x).nonempty.image _
    nonempty_future := (CompactOrbitLimits.omega e x).nonempty.image _
    past_invariant := hAmi
    future_invariant := hApi
    past_chain := hAmc
    future_chain := hApc
    past_subset := ?_
    future_subset := ?_
    past_returns := ?_
    future_returns := ?_
    past_sampled_approach := approachm
    future_sampled_approach := approachp
    past_hull_compact := hullm
    future_hull_compact := hullp
    past_hull_invariant := CompactFlowHull.invariant model.flow model.zero model.add zero_lt_one hAmi
    future_hull_invariant := CompactFlowHull.invariant model.flow model.zero model.add zero_lt_one hApi
    past_approach := CompletePathApproach.past_of_sampled model.flow model.continuous _ hullm
      keepHullm p complete hullApproachm
    future_approach := CompletePathApproach.future_of_sampled model.flow model.continuous _ hullp
      keepHullp p complete hullApproachp
  }⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact y.property
  · rintro _ ⟨y,hy,rfl⟩
    exact y.property
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨φ,hφ,harrival⟩ := omega_returns e.symm x y hy
    refine ⟨φ,hφ,?_⟩
    have arrival := continuous_subtype_val.continuousAt.tendsto.comp harrival
    simpa only [fun n => (sampled (φ n)).2,Function.comp_def] using arrival
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨φ,hφ,harrival⟩ := omega_returns e x y hy
    refine ⟨φ,hφ,?_⟩
    have arrival := continuous_subtype_val.continuousAt.tendsto.comp harrival
    simpa only [fun n => (sampled (φ n)).1,Function.comp_def] using arrival

/-- Real return times supplied directly for past-return exclusion lemmas. -/
theorem Data.past_return_times {X : Type*} [MetricSpace X] {F : ℝ → X → X} {p : ℝ → X}
    (D : Data F p) (y : X) (hy : y ∈ D.past) :
    ∃ times : ℕ → ℝ, Tendsto times atTop atBot ∧ Tendsto (fun n => p (times n)) atTop (𝓝 y) := by
  obtain ⟨φ,hφ,harrival⟩ := D.past_returns y hy
  refine ⟨fun n => -(φ n:ℝ),?_,harrival⟩
  exact tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)

/-- Real return times supplied directly for future-return exclusion lemmas. -/
theorem Data.future_return_times {X : Type*} [MetricSpace X] {F : ℝ → X → X} {p : ℝ → X}
    (D : Data F p) (y : X) (hy : y ∈ D.future) :
    ∃ times : ℕ → ℝ, Tendsto times atTop atTop ∧ Tendsto (fun n => p (times n)) atTop (𝓝 y) := by
  obtain ⟨φ,hφ,harrival⟩ := D.future_returns y hy
  exact ⟨fun n => (φ n:ℝ),tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop,harrival⟩

end
end Maths.SixSpeciesClassification.CompleteOrbitLimitPackage
