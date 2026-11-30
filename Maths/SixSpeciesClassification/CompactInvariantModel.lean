import Maths.SixSpeciesClassification.CompactCompleteOrbit
import Maths.SixSpeciesClassification.CompactChainLimits
import Maths.SixSpeciesClassification.CompactBoxInjective

/-! Actual complete orbits and sampled homeomorphisms on compact invariant
subsets of the constructed ODE flow, plus transfer of internal chains. -/
namespace Maths.SixSpeciesClassification.CompactInvariantModel
open Set Filter Function Topology
noncomputable section

theorem restrict_internal_chain_transitive {X : Type*} [MetricSpace X]
    (f : X → X) (K : Set X) (keep : MapsTo f K K)
    (chain : CompactChainLimits.InternallyChainTransitive f K) :
    CompactChainLimits.InternallyChainTransitive
      (fun z : K => (⟨f z.val,keep z.property⟩ : K)) univ := by
  classical
  intro ε hε x _ y _
  obtain ⟨n,hn,p,hp0,hpn,hpK,hstep⟩ := chain ε hε x.val x.property y.val y.property
  let q : ℕ → K := fun k => if hk : k ≤ n then ⟨p k,hpK k hk⟩ else x
  have hq (k : ℕ) (hk : k ≤ n) : (q k).val = p k := by simp only [q,dite_eq_left hk]
  refine ⟨n,hn,q,?_,?_,fun _ _ => mem_univ _,?_⟩
  · apply Subtype.ext
    simpa only [hq 0 (Nat.zero_le n)] using hp0
  · apply Subtype.ext
    simpa only [hq n le_rfl] using hpn
  · intro k hk
    change dist (f (q k).val) (q (k+1)).val < ε
    rw [hq k (by omega),hq (k+1) (by omega)]
    exact hstep k hk

theorem exists_restricted_homeomorph {X : Type*} [TopologicalSpace X] [T2Space X]
    (f : X → X) (hf : Continuous f) (injective : Function.Injective f)
    (K : Set X) (compact : IsCompact K) (invariant : f '' K = K) :
    ∃ e : K ≃ₜ K, ∀ z : K, (e z).val = f z.val := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp compact
  have keep : MapsTo f K K := by
    intro x hx
    rw [← invariant]
    exact ⟨x,hx,rfl⟩
  let fK : K → K := fun z => ⟨f z.val,keep z.property⟩
  have continuous : Continuous fK := (hf.comp continuous_subtype_val).subtype_mk _
  have bijective : Function.Bijective fK := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      exact injective (congrArg Subtype.val hxy)
    · intro y
      have hy : y.val ∈ f '' K := by rw [invariant]; exact y.property
      obtain ⟨x,hx,hxy⟩ := hy
      exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩
  let e := Equiv.ofBijective fK bijective
  exact ⟨e.toHomeomorphOfContinuousClosed continuous continuous.isClosedMap,fun _ => rfl⟩

theorem model_complete_path (f : CompactBoxFlow.State → CompactBoxFlow.State)
    (hf : ContDiff ℝ 1 f) (U : CompactBoxFlow.State) (model : CompactBoxFlow.Model f U)
    (K : Set (CompactBoxFlow.Box U))
    (invariant : ∀ t ≥ 0, model.flow t '' K = K)
    (x : CompactBoxFlow.Box U) (hx : x ∈ K) :
    ∃ p : ℝ → CompactBoxFlow.Box U, Continuous p ∧ p 0 = x ∧ (∀ t, p t ∈ K) ∧
      ∀ t s, 0 ≤ s → model.flow s (p t) = p (t+s) :=
  CompactCompleteOrbit.exists_complete_path model.flow
    (fun _ => model.continuous.comp (continuous_id.prodMk continuous_const))
    model.zero model.add (CompactBoxInjective.time_injective f hf U model) K invariant x hx

theorem model_restricted_homeomorph (f : CompactBoxFlow.State → CompactBoxFlow.State)
    (hf : ContDiff ℝ 1 f) (U : CompactBoxFlow.State) (model : CompactBoxFlow.Model f U)
    (K : Set (CompactBoxFlow.Box U)) (compact : IsCompact K)
    (t : ℝ) (ht : 0 ≤ t) (invariant : model.flow t '' K = K) :
    ∃ e : K ≃ₜ K, ∀ z : K, (e z).val = model.flow t z.val :=
  exists_restricted_homeomorph (model.flow t)
    (model.continuous.comp (continuous_const.prodMk continuous_id))
    (CompactBoxInjective.time_injective f hf U model t ht) K compact invariant

end
end Maths.SixSpeciesClassification.CompactInvariantModel
