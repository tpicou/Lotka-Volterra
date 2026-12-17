import Maths.SixSpeciesClassification.Hybrid.WallRank
import Maths.SixSpeciesClassification.FacetIntervalCompactness

/-! A time-one boundary chain with acyclic coordinate facets can meet
several ambient carriers. All carriers it meets belong to a single
strong component of the full visible graph, even when a path between
two such carriers needs some species absent on the starting facet. -/
namespace Maths.SixSpeciesClassification.Hybrid.WallComponent
open Maths.Counterexample Set Filter Function Topology
open ProfileARowCertificates (maskFace)
open ProfileAAmbientConnections (Patch)
open CompactChainLimits (InternallyChainTransitive)
open FiniteEndpointLocalization (Approaches)
open CondensedBoundaryLocalization (interval)
open CompactBoxFlow (Box)
open WallFamily (Domain)
noncomputable section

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

theorem mask_path (R : Hybrid.Face → Hybrid.Face → Prop) {a b : Fin 64}
    (path : Relation.ReflTransGen (fun s t : Fin 64 => R (maskFace s.val) (maskFace t.val)) a b) :
    Relation.ReflTransGen R (maskFace a.val) (maskFace b.val) := by
  induction path with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail step

/-- Occupied carriers are indexed by their exact supports. The component
may include additional visible vertices. No growth information is required
for any invariant probability at this step. -/
theorem one_component (B : Interaction) (r U : State)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (hU : ∀ i, 0 < U i)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (good : Hybrid.Face → Prop) (W : Domain model good)
    (acyclic : WallFacet.ProperAcyclic B r good)
    (D : Patch B r U model) (L : Set (Box U))
    (compact : IsCompact L) (nonempty : L.Nonempty)
    (invariant : model.flow 1 '' L = L)
    (chain : InternallyChainTransitive (model.flow 1) L)
    (inside : L ⊆ W.K)
    (boundary : ∀ z ∈ L, ∃ k, z.val k = 0) :
    let R := Hybrid.Edge (fun S => feasible B r S ∧ good S) (rate B r)
    ∃ a : Fin 64, (L ∩ D.carrier a).Nonempty ∧ ∀ b : Fin 64, (L ∩ D.carrier b).Nonempty →
      Relation.ReflTransGen R (maskFace a.val) (maskFace b.val) ∧
      Relation.ReflTransGen R (maskFace b.val) (maskFace a.val) := by
  classical
  let R := Hybrid.Edge (fun S => feasible B r S ∧ good S) (rate B r)
  let : Nonempty L := nonempty.to_subtype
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
  have seen (s : Fin 64) (hit : (M s).Nonempty) : good (maskFace s.val) := by
    obtain ⟨x,hx⟩ := hit
    exact W.occupied D s (inside x.property) hx
  let edge : Fin 64 → Fin 64 → Prop := fun a b => R (maskFace a.val) (maskFace b.val)
  have endpointM (x : L) : ∃ a b, Approaches e.symm x (M a) ∧ Approaches e x (M b) ∧
      (a = b → x ∈ M a) ∧ (a ≠ b → edge a b) := by
    let H := CompactFlowHull.hull model.flow 1 L
    have invariantH : ∀ t ≥ 0, model.flow t '' H = H :=
      CompactFlowHull.invariant model.flow model.zero model.add zero_lt_one invariant
    have hxH : x.val ∈ H := ⟨0,⟨le_rfl,zero_le_one⟩,x.val,x.property,model.zero x.val⟩
    obtain ⟨p,hp,hp0,hpH,complete⟩ := CompactInvariantModel.model_complete_path
      (ProfileACompactFlow.vectorField B r) smooth U model H invariantH x.val hxH
    have start : p 0 ∈ L := by rw [hp0]; exact x.property
    obtain ⟨a,b,past,future⟩ := WallFacet.endpoints principal hU good W acyclic D L compact
      invariant inside p complete start (boundary _ start)
    have sampled (n : ℕ) := CompletePathSamples.model_samples
      (ProfileACompactFlow.vectorField B r) smooth U model L e represents p complete x hp0 n
    have samplePast : Tendsto (fun n : ℕ => (e.symm^[n] x).val) atTop (𝓝ˢ (D.carrier a)) := by
      have h := past.comp (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
      simpa only [Function.comp_def,fun n => (sampled n).2] using h
    have sampleFuture : Tendsto (fun n : ℕ => (e^[n] x).val) atTop (𝓝ˢ (D.carrier b)) := by
      have h := future.comp (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa only [Function.comp_def,fun n => (sampled n).1] using h
    have actual := Hybrid.connection_of_patch B r U principal model D p complete a b past future
    have pastM : Approaches e.symm x (M a) :=
      CompactCoreApproach.subtype_approaches L e.symm x _ samplePast
    have futureM : Approaches e x (M b) :=
      CompactCoreApproach.subtype_approaches L e x _ sampleFuture
    refine ⟨a,b,pastM,futureM,?_,?_⟩
    · intro same
      have h := actual.1 same
      rwa [hp0] at h
    · intro diff
      obtain ⟨ne,src,dst,rest⟩ := actual.2 diff
      exact ⟨ne,⟨src,seen a (approaches_nonempty e.symm x (M a) pastM)⟩,
        ⟨dst,seen b (approaches_nonempty e x (M b) futureM)⟩,rest⟩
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
  let facet : Species → Set L := fun k => {x | x.val.val k = 0}
  have preserve (k : Species) (x : L) : e x ∈ facet k ↔ x ∈ facet k := by
    change (e x).val.val k = 0 ↔ x.val.val k = 0
    rw [represents]
    exact CompletePathSupport.flow_zero_iff B r U model k 1 zero_le_one x.val
  have missing (k : Species) (s : Fin 64) (hit : (M s ∩ facet k).Nonempty) :
      k ∉ maskFace s.val := by
    obtain ⟨x,hx,zero⟩ := hit
    intro hk
    exact ((D.exact_support s x.val hx).1 k hk).ne' zero
  have localCompact (k c) : IsCompact (facet k ∩ interval e e.symm M edge c) := by
    obtain ⟨rank,hr⟩ := WallRank.exists_rank B r good acyclic k
    refine FacetIntervalCompactness.compact_interval_on_facet e M compactM separateM
      invariantM edge (facet k) ?_ (fun x => (preserve k x).mpr) ?_
      (fun x _ => endpointM x) (fun s => rank (maskFace s.val))
      (fun i j hi hj h => hr _ _ (missing k i hi) (missing k j hj) h) c
    · exact isClosed_eq ((continuous_apply k).comp
        (continuous_subtype_val.comp continuous_subtype_val)) continuous_const
    · intro x hx
      exact (preserve k (e.symm x)).mp (by rwa [e.apply_symm_apply])
  obtain ⟨a,ha,all⟩ := CondensedBoundaryLocalization.resident_supports_in_one_component e e.symm
    e.continuous e.symm.continuous e.symm_apply_apply e.apply_symm_apply M compactM
    separateM invariantM edge (by
      intro x
      obtain ⟨a,b,u,v,_,d⟩ := endpointM x
      exact ⟨a,b,u,v,d⟩) facet (fun x => boundary x.val x.property) localCompact chainL
  obtain ⟨x,hx⟩ := ha
  refine ⟨a,⟨x.val,x.property,hx⟩,?_⟩
  rintro b ⟨y,hy,hit⟩
  obtain ⟨toB,fromB⟩ := all b ⟨⟨y,hy⟩,hit⟩
  exact ⟨mask_path R toB,mask_path R fromB⟩

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``mask_path, ``one_component] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.WallComponent
