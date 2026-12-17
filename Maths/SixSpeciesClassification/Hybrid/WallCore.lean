import Maths.SixSpeciesClassification.Hybrid.WallFamily

/-! Localization on a family of visible faces. This variation of Hybrid.Core
and Hybrid.Endpoints replaces prefix membership by an arbitrary predicate on
the exact support. The ambient resident patch and its connection estimates
are unchanged. The predicate is only imposed on occupied carriers and on
faces needed in the endpoint induction. -/
namespace Maths.SixSpeciesClassification.Hybrid.WallCore
open Set Filter Function Topology
open ProfileARealization PositiveEquilibriumNormalization ProfileAFormalFaces
  ProfileARowCertificates ProfileAAmbientResidentCores ProfileACompensationRules
  CompactChainLimits FiniteEndpointLocalization
open ProfileAAmbientConnections (Patch)
noncomputable section

/-- No nonempty cycle on the visible feasible proper faces. -/
def Acyclic (B : Interaction) (r : State) (good : Hybrid.Face → Prop) : Prop :=
  ¬ Cycle (fun S => Hybrid.feasible B r S ∧ good S) (Hybrid.rate B r) ∅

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

/-- An invariant sampled chain with visible supports lies on one carrier. -/
theorem exists_core_of_patch (B : Interaction) (r U : State)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (D : Patch B r U model) (L : Set (CompactBoxFlow.Box U))
    (compact : IsCompact L) (nonempty : L.Nonempty)
    (invariant : model.flow 1 '' L = L)
    (chain : InternallyChainTransitive (model.flow 1) L)
    (good : Hybrid.Face → Prop) (visible : ∀ x ∈ L, good (ProfileAStateSupport.support U x))
    (acyclic : Acyclic B r good)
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
  have seen (s : Fin 64) (hit : (M s).Nonempty) : good (maskFace s.val) := by
    obtain ⟨x,hx⟩ := hit
    have idx := ProfileAStateSupport.exact_support_index U x.val s (D.exact_support s x.val hx)
    have face := ProfileAStateSupport.index_face U x.val
    rw [idx] at face
    rw [face]
    exact visible x.val x.property
  obtain ⟨s,hs,avoid⟩ := Core.exists_sink (fun S => Hybrid.feasible B r S ∧ good S)
    (Hybrid.rate B r) ∅ acyclic (fun s => (M s).Nonempty) occupied
    (fun _ _ => Finset.empty_subset _)
  have sink (t : Fin 64) (ht : (M t).Nonempty) : ¬ edge s t := by
    rintro ⟨ne,src,dst,rest⟩
    exact avoid t ht ⟨ne,⟨src,seen s hs⟩,⟨dst,seen t ht⟩,rest⟩
  have whole := FiniteEndpointLocalization.whole_core_of_sink e e.symm e.continuous e.symm.continuous
    e.symm_apply_apply e.apply_symm_apply M compactM separateM invariantM edge endpointM chainL s hs sink
  refine ⟨s,fun x hx => ?_⟩
  have member : (⟨x,hx⟩ : L) ∈ M s := by rw [whole]; exact mem_univ _
  exact member
/-- A point on the closure of a complete path through the sampled set
lies in its compact one-step hull. Its support agrees with a sampled one. -/
theorem visible_on_path_closure (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (good : Hybrid.Face → Prop) (A : Set (CompactBoxFlow.Box U))
    (compact : IsCompact A) (invariant : model.flow 1 '' A = A)
    (visible : ∀ z ∈ A, good (ProfileAStateSupport.support U z))
    (path : ℝ → CompactBoxFlow.Box U)
    (complete : ∀ t u, 0 ≤ u → model.flow u (path t) = path (t+u))
    (start : path 0 ∈ A) :
    ∀ z ∈ closure (Set.range path), good (ProfileAStateSupport.support U z) := by
  let H := CompactFlowHull.hull model.flow 1 A
  have closed : IsClosed H :=
    (CompactFlowHull.compact model.flow model.continuous 1 compact).isClosed
  have keep : ∀ t ≥ 0, model.flow t '' H = H :=
    CompactFlowHull.invariant model.flow model.zero model.add zero_lt_one invariant
  have initial : path 0 ∈ H := ⟨0,⟨le_rfl,zero_le_one⟩,path 0,start,model.zero _⟩
  have stays : Set.range path ⊆ H := by
    rintro _ ⟨t,rfl⟩
    by_cases ht : 0 ≤ t
    · have h := keep t ht ▸ mem_image_of_mem (model.flow t) initial
      simpa only [complete 0 t ht,zero_add] using h
    · have hnt : 0 ≤ -t := neg_nonneg.mpr (lt_of_not_ge ht).le
      apply CompactBoxInjective.invariant_preimage (model.flow (-t))
        (CompactBoxInjective.time_injective _ (ProfileACompactFlow.smooth_vectorField B r) U model _ hnt)
        H (keep _ hnt)
      simpa only [complete t (-t) hnt,add_neg_cancel] using initial
  intro z hz
  obtain ⟨t,ht,y,hy,rfl⟩ := closure_minimal stays closed hz
  rw [WallFamily.support_flow model y t ht.1]
  exact visible y hy

/-- The endpoint induction needs availability only on visible faces. -/
theorem exists_endpoints_below (B : Interaction) (r U : State)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (good : Hybrid.Face → Prop)
    (acyclic : Acyclic B r good)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (D : ProfileAAmbientConnections.Patch B r U model)
    (cutoff : ℕ) (available : ∀ s : Fin 64, good (maskFace s.val) →
      (maskFace s.val).card < cutoff → Available B r U model s)
    (path : ℝ → CompactBoxFlow.Box U)
    (complete : ∀ t u, 0 ≤ u → model.flow u (path t) = path (t+u))
    (boundary : ∃ i, (path 0).val i = 0)
    (small : (ProfileAStateSupport.support U (path 0)).card < cutoff)
    (visible : ∀ z ∈ closure (Set.range path), good (ProfileAStateSupport.support U z)) :
    ∃ a b, Tendsto path atBot (𝓝ˢ (D.carrier a)) ∧ Tendsto path atTop (𝓝ˢ (D.carrier b)) := by
  classical
  have all : ∀ n : ℕ, ∀ p : ℝ → CompactBoxFlow.Box U,
      (∀ t u, 0 ≤ u → model.flow u (p t) = p (t+u)) →
      (ProfileAStateSupport.support U (p 0)).card = n →
      (∃ i, (p 0).val i = 0) → n < cutoff →
      (∀ z ∈ closure (Set.range p), good (ProfileAStateSupport.support U z)) →
      ∃ a b, Tendsto p atBot (𝓝ˢ (D.carrier a)) ∧ Tendsto p atTop (𝓝ˢ (D.carrier b)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p comp cardinal hboundary below seen
      let s := ProfileAStateSupport.index U (p 0)
      have exact (t : ℝ) : ExactSupport U s (p t) := by
        refine ⟨?_,?_⟩
        · intro i hi
          exact (CompletePathSupport.path_positive_iff B r U model p comp i t 0).mpr
            ((ProfileAStateSupport.exact_support U (p 0)).1 i hi)
        · intro i hi
          exact (CompletePathSupport.path_zero_iff B r U model p comp i t 0).mpr
            ((ProfileAStateSupport.exact_support U (p 0)).2 i hi)
      have hsproper : s.val < 63 := (ProfileAStateSupport.boundary_iff U (p 0)).mpr hboundary
      have hscard : (maskFace s.val).card = n := by
        rw [ProfileAStateSupport.index_face]
        exact cardinal
      have inc : good (maskFace s.val) := by
        rw [ProfileAStateSupport.index_face]
        exact seen (p 0) (subset_closure ⟨0,rfl⟩)
      have ready := available s inc (hscard ▸ below)
      obtain ⟨E,ident⟩ := D.data s ready
      by_cases inside : p 0 ∈ (D.carrier s)
      · have stays (t : ℝ) : p t ∈ D.carrier s := by
          by_cases ht : 0 ≤ t
          · have h := D.invariant s t ht ▸ mem_image_of_mem (model.flow t) inside
            simpa only [comp 0 t ht,zero_add] using h
          · have hnt : 0 ≤ -t := by linarith
            apply CompactBoxInjective.invariant_preimage (model.flow (-t))
              (CompactBoxInjective.time_injective _ (ProfileACompactFlow.smooth_vectorField B r) U model _ hnt)
              _ (D.invariant s _ hnt)
            simpa only [comp t (-t) hnt,add_neg_cancel] using inside
        have approach (l : Filter ℝ) : Tendsto p l (𝓝ˢ (D.carrier s)) := by
          apply CompletePathApproach.tendsto_nhdsSet_of_open
          intro O _ hO
          exact Eventually.of_forall (fun t => hO (stays t))
        exact ⟨s,s,approach atBot,approach atTop⟩
      obtain ⟨omitted,homitted⟩ := hboundary
      have omitted_absent : omitted ∉ maskFace s.val := by
        intro hi
        exact ((exact 0).1 omitted hi).ne' homitted
      obtain ⟨L⟩ := CompleteOrbitLimitPackage.exists_data
        (ProfileACompactFlow.vectorField B r) (ProfileACompactFlow.smooth_vectorField B r) U model p comp
      have smaller_limit (A : Set (CompactBoxFlow.Box U)) (hAc : IsCompact A)
          (hAn : A.Nonempty) (hAi : model.flow 1 '' A = A)
          (hAchain : CompactChainLimits.InternallyChainTransitive (model.flow 1) A)
          (returns : ∀ y ∈ A, ∃ times : ℕ → ℝ, Tendsto (p ∘ times) atTop (𝓝 y))
          (noInterior : ∀ y ∈ A, ¬ExactSupport U s y) :
          ∃ a : Fin 64, A ⊆ (D.carrier a) := by
        have absent (y : CompactBoxFlow.Box U) (hy : y ∈ A) (i : Fin 6)
            (hi : i ∉ maskFace s.val) : y.val i = 0 := by
          obtain ⟨times,hreturns⟩ := returns y hy
          exact CompletePathSupport.zero_at_limit atTop B r U model p comp times y hreturns i
            ((exact 0).2 i hi)
        have seenA : ∀ y ∈ A, good (ProfileAStateSupport.support U y) := by
          intro y hy
          obtain ⟨times,hreturns⟩ := returns y hy
          have mem : y ∈ closure (Set.range p) :=
            isClosed_closure.mem_of_tendsto hreturns
              (Eventually.of_forall (fun k => subset_closure ⟨times k,rfl⟩))
          exact seen y mem
        apply exists_core_of_patch B r U principal model D A
          hAc hAn hAi hAchain good seenA acyclic
        intro orbit orbit_complete hstart
        have lower := ProfileAStateSupport.support_card_lt_of_not_exact U (orbit 0) s
          (absent (orbit 0) hstart) (noInterior (orbit 0) hstart)
        rw [hscard] at lower
        exact ih _ lower orbit orbit_complete rfl
          ⟨omitted,absent (orbit 0) hstart omitted omitted_absent⟩ (lt_trans lower below)
          (visible_on_path_closure B r U model good A hAc hAi seenA orbit orbit_complete hstart)
      have infeasible (notEligible : ¬Eligible B r s) :
          ∃ i : maskFace s.val, formalFace B r (maskFace s.val) i ≤ 0 := by
        have notPhysical : ¬Physical B r s.val := fun hp => notEligible ⟨hsproper,hp⟩
        simp only [Physical,not_forall] at notPhysical
        obtain ⟨i,hi⟩ := notPhysical
        push Not at hi
        exact ⟨⟨i,hi.1⟩,hi.2⟩
      have pastNoInterior (y : CompactBoxFlow.Box U) (hy : y ∈ L.past) :
          ¬ExactSupport U s y := by
        intro hyExact
        obtain ⟨times,remote,returns⟩ := L.past_return_times y hy
        by_cases eligible : Eligible B r s
        · apply inside
          rw [← ident]
          exact ProfileAAmbientPastReturn.actual_past_return_of_available B r U model s ready eligible E
            p exact comp times remote y hyExact returns
        · obtain ⟨i,hi⟩ := infeasible eligible
          exact InfeasibleResidentReturn.no_interior_return_of_principal B r U principal model (maskFace s.val)
            i hi p comp (exact 0) y hyExact times (Or.inr remote) returns
      obtain ⟨a,ha⟩ := smaller_limit L.past L.compact_past L.nonempty_past L.past_invariant
        L.past_chain (by
          intro y hy
          obtain ⟨times,_,returns⟩ := L.past_return_times y hy
          exact ⟨times,returns⟩) pastNoInterior
      have hull_subset (A : Set (CompactBoxFlow.Box U)) (b : Fin 64)
          (sub : A ⊆ (D.carrier b)) : CompactFlowHull.hull model.flow 1 A ⊆ (D.carrier b) := by
        rintro _ ⟨t,ht,z,hz,rfl⟩
        exact (D.invariant b) t ht.1 ▸ mem_image_of_mem (model.flow t) (sub hz)
      have past : Tendsto p atBot (𝓝ˢ (D.carrier a)) :=
        L.past_approach.mono_right (nhdsSet_mono (hull_subset L.past a ha))
      by_cases eligible : Eligible B r s
      · refine ⟨a,s,past,?_⟩
        apply CompletePathApproach.tendsto_nhdsSet_of_open
        intro O hO hDO
        have hevent := E.attracts eligible (p 0) (exact 0) O hO (ident ▸ hDO)
        filter_upwards [hevent,eventually_ge_atTop (0:ℝ)] with t ht ht0
        simpa only [comp 0 t ht0,zero_add] using ht
      · obtain ⟨i,hi⟩ := infeasible eligible
        have futureNoInterior (y : CompactBoxFlow.Box U) (hy : y ∈ L.future) :
            ¬ExactSupport U s y := by
          intro hyExact
          obtain ⟨times,remote,returns⟩ := L.future_return_times y hy
          exact InfeasibleResidentReturn.no_interior_return_of_principal B r U principal model (maskFace s.val)
            i hi p comp (exact 0) y hyExact times (Or.inl remote) returns
        obtain ⟨b,hb⟩ := smaller_limit L.future L.compact_future L.nonempty_future L.future_invariant
          L.future_chain (by
            intro y hy
            obtain ⟨times,_,returns⟩ := L.future_return_times y hy
            exact ⟨times,returns⟩) futureNoInterior
        exact ⟨a,b,past,L.future_approach.mono_right
          (nhdsSet_mono (hull_subset L.future b hb))⟩
  exact all _ path complete rfl boundary small visible

/-- A sampled compact boundary chain below the cutoff lies in one resident
core. The visibility condition is needed only on the sampled set. -/
theorem core_of_small_set (B : Interaction) (r U : State)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (good : Hybrid.Face → Prop)
    (acyclic : Acyclic B r good)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (D : ProfileAAmbientConnections.Patch B r U model)
    (cutoff : ℕ) (available : ∀ s : Fin 64, good (maskFace s.val) →
      (maskFace s.val).card < cutoff → Available B r U model s)
    (A : Set (CompactBoxFlow.Box U)) (compact : IsCompact A)
    (nonempty : A.Nonempty) (invariant : model.flow 1 '' A = A)
    (chain : CompactChainLimits.InternallyChainTransitive (model.flow 1) A)
    (visible : ∀ z ∈ A, good (ProfileAStateSupport.support U z))
    (boundary : ∀ z ∈ A, ∃ i, z.val i = 0)
    (small : ∀ z ∈ A, (ProfileAStateSupport.support U z).card < cutoff) :
    ∃ s : Fin 64, A ⊆ D.carrier s := by
  apply exists_core_of_patch B r U principal model D A
    compact nonempty invariant chain good visible acyclic
  intro path complete start
  exact exists_endpoints_below B r U principal good acyclic model D cutoff available path complete
    (boundary _ start) (small _ start)
    (visible_on_path_closure B r U model good A compact invariant visible path complete start)


set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``exists_core_of_patch, ``visible_on_path_closure, ``exists_endpoints_below, ``core_of_small_set] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.WallCore
