import Maths.SixSpeciesClassification.ProfileAAmbientConnections
import Maths.SixSpeciesClassification.ProfileAProperGraph
import Maths.SixSpeciesClassification.CompactInvariantModel
import Maths.SixSpeciesClassification.CompletePathSamples
import Maths.SixSpeciesClassification.CompactCoreApproach
import Maths.SixSpeciesClassification.CompactFlowHull

/-! The proper-facet induction container. Once actual complete paths have
resident endpoints, a compact sampled chain-transitive set in one proper
coordinate facet lies in one constructed resident core. -/
namespace Maths.SixSpeciesClassification.ProfileAProperLimitCore
open Set Filter Function Topology
open ProfileARealization PositiveEquilibriumNormalization ProfileAFormalFaces
  ProfileARowCertificates ProfileAAmbientResidentCores ProfileAProperGraphCommon
  CompactChainLimits FiniteEndpointLocalization
open ProfileAAmbientConnections (Patch)
noncomputable section

private theorem cores_separate (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (D : Patch B r U model) : Pairwise (fun s t => Disjoint (D.carrier s) (D.carrier t)) := by
  intro s t hst
  apply Set.disjoint_left.mpr
  intro z hs ht
  apply hst
  have injective : Function.Injective (fun s : Fin 64 => maskFace s.val) := by decide
  apply injective
  ext i
  constructor
  · intro hi
    by_contra hn
    have positive := (D.exact_support s z hs).1 i hi
    rw [(D.exact_support t z ht).2 i hn] at positive
    exact lt_irrefl 0 positive
  · intro hi
    by_contra hn
    have positive := (D.exact_support t z ht).1 i hi
    rw [(D.exact_support s z hs).2 i hn] at positive
    exact lt_irrefl 0 positive

private theorem approaches_nonempty {X : Type*} [MetricSpace X]
    (f : X → X) (x : X) (M : Set X) (h : Approaches f x M) : M.Nonempty := by
  by_contra hn
  have empty : M = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
  obtain ⟨n,hn⟩ := (h ∅ isOpen_empty (by rw [empty])).exists
  exact hn

/-- The only induction premise concerns actual complete-path endpoints.
All graph, homoclinic, restricted-flow, and finite sink obligations are
derived here from the original model and the checked actual core family. -/
theorem exists_core_of_patch (B : Interaction) (r U : State)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (sinks : ProfileAProperGraphCommon.FacetSinks B r)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (D : Patch B r U model) (L : Set (CompactBoxFlow.Box U))
    (compact : IsCompact L) (nonempty : L.Nonempty)
    (invariant : model.flow 1 '' L = L)
    (chain : InternallyChainTransitive (model.flow 1) L)
    (omitted : Fin 6) (facet : ∀ x ∈ L, x.val omitted = 0)
    (endpoints : ∀ path : ℝ → CompactBoxFlow.Box U,
      (∀ t s, 0 ≤ s → model.flow s (path t) = path (t+s)) → path 0 ∈ L →
      ∃ a b : Fin 64, Tendsto path atBot (𝓝ˢ (D.carrier a)) ∧
        Tendsto path atTop (𝓝ˢ (D.carrier b))) :
    ∃ s : Fin 64, L ⊆ (D.carrier s) := by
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
    exact Set.disjoint_left.mp (cores_separate B r U model D hst) hs ht
  have injective := CompactBoxInjective.time_injective
    (ProfileACompactFlow.vectorField B r) smooth U model 1 zero_le_one
  have invariantM (s : Fin 64) : e '' M s = M s := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      change (e z).val ∈ (D.carrier s)
      rw [represents]
      exact (D.invariant s) 1 zero_le_one ▸ mem_image_of_mem (model.flow 1) hz
    · intro z hz
      have hz' : z.val ∈ model.flow 1 '' (D.carrier s) := by
        rw [(D.invariant s) 1 zero_le_one]
        exact hz
      obtain ⟨y,hy,hey⟩ := hz'
      have cancel : model.flow 1 (e.symm z).val = z.val := by
        rw [← represents,e.apply_symm_apply]
      have equal : (e.symm z).val = y := injective (cancel.trans hey.symm)
      refine ⟨e.symm z,?_,e.apply_symm_apply z⟩
      change (e.symm z).val ∈ (D.carrier s)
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
    obtain ⟨a,b,past,future⟩ := endpoints p complete (by rw [hp0]; exact x.property)
    have sampled (n : ℕ) := CompletePathSamples.model_samples
      (ProfileACompactFlow.vectorField B r) smooth U model L e represents p complete x hp0 n
    have samplePast : Tendsto (fun n : ℕ => (e.symm^[n] x).val) atTop (𝓝ˢ (D.carrier a)) := by
      have h := past.comp (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
      simpa only [Function.comp_def,fun n => (sampled n).2] using h
    have sampleFuture : Tendsto (fun n : ℕ => (e^[n] x).val) atTop (𝓝ˢ (D.carrier b)) := by
      have h := future.comp (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa only [Function.comp_def,fun n => (sampled n).1] using h
    have actual := ProfileAAmbientConnections.connection_of_patch B r U principal model D p complete
      a b past future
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
  let active : Nat → Prop := fun n => ∃ s : Fin 64, s.val = n ∧ (M s).Nonempty
  have activeNonempty : ∃ n, active n := by
    obtain ⟨x,hx⟩ := nonempty
    obtain ⟨a,b,ha,hb,homoclinic,connection⟩ := endpointM ⟨x,hx⟩
    exact ⟨a.val,a,rfl,approaches_nonempty e.symm ⟨x,hx⟩ (M a) ha⟩
  obtain ⟨n,hn,sink⟩ := sinks omitted active
    (by rintro n ⟨s,rfl,hs⟩; exact s.isLt)
    (by
      rintro n ⟨s,rfl,z,hz⟩ hpresent
      have resident : omitted ∈ maskFace s.val := by simpa [maskFace] using hpresent
      have positive := (D.exact_support s z.val hz).1 omitted resident
      rw [facet z.val z.property] at positive
      exact lt_irrefl 0 positive)
    activeNonempty
    (by
      rintro n ⟨s,rfl,z,hz⟩
      exact (D.eligible s ⟨z.val,hz⟩).2)
  obtain ⟨s,hs,nonemptyM⟩ := hn
  have whole := FiniteEndpointLocalization.whole_core_of_sink e e.symm e.continuous e.symm.continuous
    e.symm_apply_apply e.apply_symm_apply M compactM separateM invariantM edge endpointM chainL s nonemptyM
    (by
      intro t ht
      change ¬ WeakEdge B r s.val t.val
      rw [hs]
      exact sink t.val ⟨t,rfl,ht⟩)
  refine ⟨s,fun x hx => ?_⟩
  have member : (⟨x,hx⟩ : L) ∈ M s := by rw [whole]; exact mem_univ _
  exact member

theorem exists_core_of_face_conditions (B : Interaction) (r U : State)
    (conditions : ProfileAResidentPersistence.FaceConditions B r)
    (sinks : ProfileAProperGraphCommon.FacetSinks B r) (hU : ∀ i, 0 < U i)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (D : Data B r U model) (L : Set (CompactBoxFlow.Box U))
    (compact : IsCompact L) (nonempty : L.Nonempty)
    (invariant : model.flow 1 '' L = L)
    (chain : InternallyChainTransitive (model.flow 1) L)
    (omitted : Fin 6) (facet : ∀ x ∈ L, x.val omitted = 0)
    (endpoints : ∀ path : ℝ → CompactBoxFlow.Box U,
      (∀ t s, 0 ≤ s → model.flow s (path t) = path (t+s)) → path 0 ∈ L →
      ∃ a b : Fin 64, Tendsto path atBot (𝓝ˢ (D a).carrier) ∧
        Tendsto path atTop (𝓝ˢ (D b).carrier)) :
    ∃ s : Fin 64, L ⊆ (D s).carrier :=
  exists_core_of_patch B r U conditions.principal sinks model
    (Patch.of_data D (available_of_conditions B r U conditions hU model))
    L compact nonempty invariant chain omitted facet endpoints

theorem exists_core (B : Interaction) (r q U : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (hU : ∀ i, 0 < U i)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (D : Data B r U model) (L : Set (CompactBoxFlow.Box U))
    (compact : IsCompact L) (nonempty : L.Nonempty)
    (invariant : model.flow 1 '' L = L)
    (chain : InternallyChainTransitive (model.flow 1) L)
    (omitted : Fin 6) (facet : ∀ x ∈ L, x.val omitted = 0)
    (endpoints : ∀ path : ℝ → CompactBoxFlow.Box U,
      (∀ t s, 0 ≤ s → model.flow s (path t) = path (t+s)) → path 0 ∈ L →
      ∃ a b : Fin 64, Tendsto path atBot (𝓝ˢ (D a).carrier) ∧
        Tendsto path atTop (𝓝ˢ (D b).carrier)) :
    ∃ s : Fin 64, L ⊆ (D s).carrier :=
  exists_core_of_face_conditions B r U
    (ProfileAResidentPersistence.canonical_conditions B r q hB hq heq)
    (ProfileAProperGraph.exists_sink B r q hB hq heq) hU model D L compact nonempty invariant chain
    omitted facet endpoints

end
end Maths.SixSpeciesClassification.ProfileAProperLimitCore
