import Maths.SixSpeciesClassification.Hybrid.Edges
import Maths.SixSpeciesClassification.ProfileAProperLimitCore
import Mathlib.Data.Finset.Max

/-! Localization in a prefix region. The restriction to a compact time-one
system and the sampling argument follow ProfileAProperLimitCore. Here there
need be no species missing throughout the set. We use strict source gains
and the acyclicity of just the supports containing the specified prefix. -/
namespace Maths.SixSpeciesClassification.Hybrid.Core
open Set Filter Function Topology
open ProfileARealization PositiveEquilibriumNormalization ProfileAFormalFaces
  ProfileARowCertificates ProfileAAmbientResidentCores
  CompactChainLimits FiniteEndpointLocalization
open ProfileAAmbientConnections (Patch)
noncomputable section

/-- Among active masks choose a support with the fewest strict successors.
A single outgoing restricted edge would strictly decrease that number.
In particular the active set need not contain every feasible face. -/
theorem exists_sink (f : Hybrid.Face → Prop) (g : Hybrid.Face → Hybrid.Species → ℝ)
    (P : Hybrid.Face) (acyclic : ¬ Cycle f g P)
    (active : Fin 64 → Prop) (nonempty : ∃ s, active s)
    (contains : ∀ s, active s → P ⊆ maskFace s.val) :
    ∃ s, active s ∧ ∀ t, active t → ¬ Edge f g (maskFace s.val) (maskFace t.val) := by
  classical
  let V := Finset.univ.filter active
  let R := Restricted f g P
  let reach (s : Fin 64) := Finset.univ.filter fun t : Fin 64 =>
    Relation.TransGen R (maskFace s.val) (maskFace t.val)
  have memV (s : Fin 64) : s ∈ V ↔ active s := by simp [V]
  have mem (s t : Fin 64) : t ∈ reach s ↔
      Relation.TransGen R (maskFace s.val) (maskFace t.val) := by simp [reach]
  have populated : V.Nonempty := by
    obtain ⟨s,hs⟩ := nonempty
    exact ⟨s,(memV s).mpr hs⟩
  obtain ⟨s,hs,least⟩ := Finset.exists_min_image V (fun i => (reach i).card) populated
  have act := (memV s).mp hs
  refine ⟨s,act,?_⟩
  intro t ht out
  have step : Relation.TransGen R (maskFace s.val) (maskFace t.val) :=
    .single ⟨contains s act,contains t ht,out⟩
  have smaller : reach t ⊂ reach s := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · intro u hu
      exact (mem s u).mpr (step.trans ((mem t u).mp hu))
    · intro eq
      have loop : t ∈ reach t := by rw [eq]; exact (mem s t).mpr step
      exact acyclic ⟨maskFace t.val,(mem t t).mp loop⟩
  exact (not_lt_of_ge (least t ((memV t).mpr ht))) (Finset.card_lt_card smaller)

private theorem separate (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (D : Patch B r U model) : Pairwise (fun s t => Disjoint (D.carrier s) (D.carrier t)) := by
  intro s t hst
  apply Set.disjoint_left.mpr
  intro z hs ht
  apply hst
  have first := ProfileAStateSupport.exact_support_index U z s (D.exact_support s z hs)
  have second := ProfileAStateSupport.exact_support_index U z t (D.exact_support t z ht)
  exact first.symm.trans second

private theorem approaches_nonempty {X : Type*} [MetricSpace X]
    (f : X → X) (x : X) (M : Set X) (h : Approaches f x M) : M.Nonempty := by
  by_contra hn
  have empty : M = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
  obtain ⟨n,hn⟩ := (h ∅ isOpen_empty (by rw [empty])).exists
  exact hn

/-- A compact invariant chain-transitive set over P belongs to one
resident carrier if every complete path through it has resident endpoints
and the strict-gain graph over P has no closed walk. The proper-support
condition is already part of Patch.eligible for each inhabited carrier. -/
theorem exists_core_of_patch (B : Interaction) (r U : State)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (D : Patch B r U model) (L : Set (CompactBoxFlow.Box U))
    (compact : IsCompact L) (nonempty : L.Nonempty)
    (invariant : model.flow 1 '' L = L)
    (chain : InternallyChainTransitive (model.flow 1) L)
    (P : Hybrid.Face) (positive : ∀ x ∈ L, ∀ i ∈ P, 0 < x.val i)
    (acyclic : ¬ Cycle (Hybrid.feasible B r) (Hybrid.rate B r) P)
    (endpoints : ∀ path : ℝ → CompactBoxFlow.Box U,
      (∀ t s, 0 ≤ s → model.flow s (path t) = path (t+s)) → path 0 ∈ L →
      ∃ a b : Fin 64, Tendsto path atBot (𝓝ˢ (D.carrier a)) ∧
        Tendsto path atTop (𝓝ˢ (D.carrier b))) :
    ∃ s : Fin 64, L ⊆ D.carrier s := by
  classical
  let : CompactSpace L := isCompact_iff_compactSpace.mp compact
  have smooth := ProfileACompactFlow.smooth_vectorField B r
  obtain ⟨e,represents⟩ := CompactInvariantModel.model_restricted_homeomorph
    (ProfileACompactFlow.vectorField B r) smooth U model L compact 1 zero_le_one invariant
  let M : Fin 64 → Set L := fun s => Subtype.val ⁻¹' (D.carrier s)
  have compactM (s : Fin 64) : IsCompact (M s) :=
    ((D.compact s).isClosed.preimage continuous_subtype_val).isCompact
  have separateM : Pairwise (fun s t => Disjoint (M s) (M t)) := by
    intro s t hst
    apply Set.disjoint_left.mpr
    intro z hs ht
    exact Set.disjoint_left.mp (separate B r U model D hst) hs ht
  have injective := CompactBoxInjective.time_injective
    (ProfileACompactFlow.vectorField B r) smooth U model 1 zero_le_one
  have invariantM (s : Fin 64) : e '' M s = M s := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      change (e z).val ∈ D.carrier s
      rw [represents]
      exact (D.invariant s) 1 zero_le_one ▸ mem_image_of_mem (model.flow 1) hz
    · intro z hz
      have hz' : z.val ∈ model.flow 1 '' D.carrier s := by
        rw [(D.invariant s) 1 zero_le_one]
        exact hz
      obtain ⟨y,hy,hey⟩ := hz'
      have cancel : model.flow 1 (e.symm z).val = z.val := by
        rw [← represents,e.apply_symm_apply]
      have equal : (e.symm z).val = y := injective (cancel.trans hey.symm)
      refine ⟨e.symm z,?_,e.apply_symm_apply z⟩
      change (e.symm z).val ∈ D.carrier s
      rwa [equal]
  let edge : Fin 64 → Fin 64 → Prop := fun a b =>
    Edge (Hybrid.feasible B r) (Hybrid.rate B r) (maskFace a.val) (maskFace b.val)
  have endpointM (x : L) : ∃ a b, Approaches e.symm x (M a) ∧ Approaches e x (M b) ∧
      (a = b → x ∈ M a) ∧ (a ≠ b → edge a b) := by
    let H := CompactFlowHull.hull model.flow 1 L
    have invariantH : ∀ t ≥ 0, model.flow t '' H = H :=
      CompactFlowHull.invariant model.flow model.zero model.add zero_lt_one invariant
    have hxH : x.val ∈ H := ⟨0,⟨le_rfl,zero_le_one⟩,x.val,x.property,model.zero x.val⟩
    obtain ⟨p,hp,hp0,hpH,complete⟩ := CompactInvariantModel.model_complete_path
      (ProfileACompactFlow.vectorField B r) smooth U model H invariantH x.val hxH
    obtain ⟨a,b,past,future⟩ := endpoints p complete (by rw [hp0]; exact x.property)
    have sampled (n : ℕ) := CompletePathSamples.model_samples
      (ProfileACompactFlow.vectorField B r) smooth U model L e represents p complete x hp0 n
    have samplePast : Tendsto (fun n : ℕ => (e.symm^[n] x).val) atTop (𝓝ˢ (D.carrier a)) := by
      have h := past.comp (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
      simpa only [Function.comp_def,fun n => (sampled n).2] using h
    have sampleFuture : Tendsto (fun n : ℕ => (e^[n] x).val) atTop (𝓝ˢ (D.carrier b)) := by
      have h := future.comp (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa only [Function.comp_def,fun n => (sampled n).1] using h
    have actual := Hybrid.connection_of_patch B r U principal model D p complete a b past future
    refine ⟨a,b,CompactCoreApproach.subtype_approaches L e.symm x _ samplePast,
      CompactCoreApproach.subtype_approaches L e x _ sampleFuture,?_,actual.2⟩
    intro same
    have h := actual.1 same
    rwa [hp0] at h
  have keepL : MapsTo (model.flow 1) L L := by
    intro x hx
    exact invariant ▸ mem_image_of_mem (model.flow 1) hx
  have chainL : InternallyChainTransitive e univ := by
    have h := CompactInvariantModel.restrict_internal_chain_transitive (model.flow 1) L keepL chain
    have equal : (fun z : L => (⟨model.flow 1 z.val,keepL z.property⟩ : L)) = e := by
      funext z
      apply Subtype.ext
      exact (represents z).symm
    rwa [equal] at h
  have occupied : ∃ s : Fin 64, (M s).Nonempty := by
    obtain ⟨x,hx⟩ := nonempty
    obtain ⟨a,_,past,_⟩ := endpointM ⟨x,hx⟩
    exact ⟨a,approaches_nonempty e.symm ⟨x,hx⟩ (M a) past⟩
  have contains (s : Fin 64) (hit : (M s).Nonempty) : P ⊆ maskFace s.val := by
    obtain ⟨x,hx⟩ := hit
    intro i hi
    by_contra absent
    have pos := positive x.val x.property i hi
    rw [(D.exact_support s x.val hx).2 i absent] at pos
    exact lt_irrefl 0 pos
  obtain ⟨s,hs,sink⟩ := exists_sink (Hybrid.feasible B r) (Hybrid.rate B r) P acyclic
    (fun s => (M s).Nonempty) occupied contains
  have whole := FiniteEndpointLocalization.whole_core_of_sink e e.symm e.continuous e.symm.continuous
    e.symm_apply_apply e.apply_symm_apply M compactM separateM invariantM edge endpointM chainL s hs sink
  refine ⟨s,fun x hx => ?_⟩
  have member : (⟨x,hx⟩ : L) ∈ M s := by rw [whole]; exact mem_univ _
  exact member

end

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``exists_sink, ``exists_core_of_patch] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Core
