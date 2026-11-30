import Maths.SixSpeciesClassification.ProfileABoundaryEndpoints
import Maths.SixSpeciesClassification.ProfileACycleUnion
import Maths.SixSpeciesClassification.ProfileAStateSupport

/-! Actual boundary chain sets lie in one resident core, or every resident
core meeting them belongs to the checked two-sided good support family.
No individual cyclic-vertex assertion is made for branching graph sets. -/

namespace Maths.SixSpeciesClassification.ProfileAChainCoreDichotomy
open Set Filter Function Topology
open ProfileARealization PositiveEquilibriumNormalization ProfileAFormalFaces
  ProfileARowCertificates ProfileAAmbientResidentCores ProfileAProperGraphCommon
  CompactChainLimits FiniteEndpointLocalization
noncomputable section

theorem single_or_two_sided (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (D : Data B r U model) (L : Set (CompactBoxFlow.Box U))
    (compact : IsCompact L) (invariant : model.flow 1 '' L = L)
    (chain : InternallyChainTransitive (model.flow 1) L)
    (endpoints : ∀ (p : ℝ → CompactBoxFlow.Box U),
      (∀ t u, 0 ≤ u → model.flow u (p t) = p (t+u)) → p 0 ∈ L →
      ∃ a b : Fin 64, Tendsto p atBot (𝓝ˢ (D a).carrier) ∧
        Tendsto p atTop (𝓝ˢ (D b).carrier) ∧
        (a = b → p 0 ∈ (D a).carrier) ∧ (a ≠ b → WeakEdge B r a.val b.val)) :
    (∃ s : Fin 64, L ⊆ (D s).carrier) ∨ ∃ active : Nat → Prop,
      (∀ n, active n → n < 63) ∧ (∀ n, active n → ProfileACompensationRules.Physical B r n) ∧
      (∀ n, active n → ∃ m, active m ∧ WeakEdge B r n m) ∧
      (∀ n, active n → ∃ m, active m ∧ WeakEdge B r m n) ∧
      (∀ s : Fin 64, (L ∩ (D s).carrier).Nonempty → active s.val) := by
  classical
  let : CompactSpace L := isCompact_iff_compactSpace.mp compact
  have smooth := ProfileACompactFlow.smooth_vectorField B r
  obtain ⟨e,represents⟩ := CompactInvariantModel.model_restricted_homeomorph
    (ProfileACompactFlow.vectorField B r) smooth U model L compact 1 zero_le_one invariant
  let M : Fin 64 → Set L := fun s => Subtype.val ⁻¹' (D s).carrier
  have compactM (s : Fin 64) : IsCompact (M s) :=
    ((D s).compact.isClosed.preimage continuous_subtype_val).isCompact
  have separateM : Pairwise (fun s t => Disjoint (M s) (M t)) := by
    intro s t hst
    apply Set.disjoint_left.mpr
    intro z hs ht
    exact Set.disjoint_left.mp (ProfileAStateSupport.cores_pairwise_disjoint D hst) hs ht
  have injective := CompactBoxInjective.time_injective
    (ProfileACompactFlow.vectorField B r) smooth U model 1 zero_le_one
  have invariantM (s : Fin 64) : e '' M s = M s := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      change (e z).val ∈ (D s).carrier
      rw [represents]
      exact (D s).invariant 1 zero_le_one ▸ mem_image_of_mem (model.flow 1) hz
    · intro z hz
      have hz' : z.val ∈ model.flow 1 '' (D s).carrier := by
        rw [(D s).invariant 1 zero_le_one]
        exact hz
      obtain ⟨y,hy,hey⟩ := hz'
      have cancel : model.flow 1 (e.symm z).val = z.val := by
        rw [← represents,e.apply_symm_apply]
      have equal : (e.symm z).val = y := injective (cancel.trans hey.symm)
      refine ⟨e.symm z,?_,e.apply_symm_apply z⟩
      change (e.symm z).val ∈ (D s).carrier
      rwa [equal]
  let edge : Fin 64 → Fin 64 → Prop := fun a b => WeakEdge B r a.val b.val
  have endpointM (x : L) : ∃ a b, Approaches e.symm x (M a) ∧ Approaches e x (M b) ∧
      (a = b → x ∈ M a) ∧ (a ≠ b → edge a b) := by
    let H := CompactFlowHull.hull model.flow 1 L
    have invariantH : ∀ t ≥ 0, model.flow t '' H = H :=
      CompactFlowHull.invariant model.flow model.zero model.add zero_lt_one invariant
    have hxH : x.val ∈ H := ⟨0,⟨le_rfl,zero_le_one⟩,x.val,x.property,model.zero x.val⟩
    obtain ⟨p,hp,hp0,hpH,complete⟩ := CompactInvariantModel.model_complete_path
      (ProfileACompactFlow.vectorField B r) smooth U model H invariantH x.val hxH
    obtain ⟨a,b,past,future,actual⟩ := endpoints p complete (hp0 ▸ x.property)
    have sampled (n : ℕ) := CompletePathSamples.model_samples
      (ProfileACompactFlow.vectorField B r) smooth U model L e represents p complete x hp0 n
    have samplePast : Tendsto (fun n : ℕ => (e.symm^[n] x).val) atTop (𝓝ˢ (D a).carrier) := by
      have h := past.comp (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
      simpa only [Function.comp_def,fun n => (sampled n).2] using h
    have sampleFuture : Tendsto (fun n : ℕ => (e^[n] x).val) atTop (𝓝ˢ (D b).carrier) := by
      have h := future.comp (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa only [Function.comp_def,fun n => (sampled n).1] using h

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
  by_cases single : ∃ s : Fin 64, L ⊆ (D s).carrier
  · exact Or.inl single
  have outside (s : Fin 64) : ∃ x : L, x ∉ M s := by
    by_contra! h
    exact single ⟨s,fun z hz => h ⟨z,hz⟩⟩
  let active : Nat → Prop := fun n => ∃ s : Fin 64, s.val = n ∧ (M s).Nonempty
  have bounded : ∀ n, active n → n < 63 := by
    rintro n ⟨s,rfl,z,hz⟩
    exact ((D s).nonempty_iff.mp ⟨z.val,hz⟩).1
  have physical : ∀ n, active n → ProfileACompensationRules.Physical B r n := by
    rintro n ⟨s,rfl,z,hz⟩
    exact ((D s).nonempty_iff.mp ⟨z.val,hz⟩).2
  have next : ∀ n, active n → ∃ m, active m ∧ WeakEdge B r n m := by
    rintro n ⟨s,rfl,hs⟩
    obtain ⟨t,hedge,hne,ht⟩ := FiniteEndpointLocalization.outgoing
      e e.symm e.continuous e.symm.continuous e.symm_apply_apply e.apply_symm_apply
      M compactM separateM invariantM edge endpointM chainL s hs (outside s)
    exact ⟨t.val,⟨t,rfl,ht⟩,hedge⟩
  have previous : ∀ n, active n → ∃ m, active m ∧ WeakEdge B r m n := by
    rintro n ⟨s,rfl,hs⟩
    obtain ⟨t,hedge,hne,ht⟩ := FiniteEndpointLocalization.incoming
      e e.symm e.continuous e.symm.continuous e.symm_apply_apply e.apply_symm_apply
      M compactM separateM invariantM edge endpointM chainL s hs (outside s)
    exact ⟨t.val,⟨t,rfl,ht⟩,hedge⟩
  refine Or.inr ⟨active,bounded,physical,next,previous,?_⟩
  rintro s ⟨z,hzL,hz⟩
  exact ⟨s,rfl,⟨⟨z,hzL⟩,hz⟩⟩

theorem dichotomy (B : Interaction) (r q U : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (hU : ∀ i, 0 < U i)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (D : Data B r U model) (L : Set (CompactBoxFlow.Box U))
    (compact : IsCompact L) (invariant : model.flow 1 '' L = L)
    (chain : InternallyChainTransitive (model.flow 1) L)
    (boundary : ∀ x ∈ L, ∃ i, x.val i = 0) :
    (∃ s : Fin 64, L ⊆ (D s).carrier) ∨
      ∀ s : Fin 64, (L ∩ (D s).carrier).Nonempty →
        ProfileACycleGraphCommon.Good B r s.val := by
  have result := single_or_two_sided B r U model D L compact invariant chain (by
    intro p complete start
    obtain ⟨a,b,past,future⟩ := ProfileABoundaryEndpoints.exists_endpoints
      B r q U hB hq heq hU model D p complete (boundary _ start)
    exact ⟨a,b,past,future,ProfileAAmbientConnections.connection B r q U hB hq heq hU
      model D p complete a b past future⟩)
  rcases result with single | ⟨active,bounded,physical,next,previous,hit⟩
  · exact Or.inl single
  · have good := ProfileACycleUnion.two_sided_good B r q hB hq heq active
      bounded physical next previous
    exact Or.inr (fun s hs => good s.val (hit s hs))

end
end Maths.SixSpeciesClassification.ProfileAChainCoreDichotomy
