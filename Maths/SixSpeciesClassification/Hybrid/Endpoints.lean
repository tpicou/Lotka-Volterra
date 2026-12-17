import Maths.SixSpeciesClassification.Hybrid.Core
import Maths.SixSpeciesClassification.ProfileABoundaryEndpoints

/-! Two resident endpoints under a strict-gain hypothesis on a prefix.
The transfer of the positivity hypothesis uses a compact invariant hull.
This allows limit sets for the sampled map even when the flow between
successive samples leaves those sets. -/
namespace Maths.SixSpeciesClassification.Hybrid
open Set Filter Function Topology
open ProfileARealization PositiveEquilibriumNormalization ProfileAFormalFaces
  ProfileARowCertificates ProfileACompensationRules ProfileAAmbientResidentCores
noncomputable section

/-- Every complete orbit through the sampled invariant set remains in
its compact one-step hull, also at negative times by injectivity. Every
prefix coordinate is positive on the entire hull and thus on the closure
of the orbit. -/
theorem positive_on_path_closure (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (P : Hybrid.Face) (A : Set (CompactBoxFlow.Box U))
    (compact : IsCompact A) (invariant : model.flow 1 '' A = A)
    (positive : ∀ z ∈ A, ∀ i ∈ P, 0 < z.val i)
    (path : ℝ → CompactBoxFlow.Box U)
    (complete : ∀ t u, 0 ≤ u → model.flow u (path t) = path (t+u))
    (start : path 0 ∈ A) :
    ∀ z ∈ closure (Set.range path), ∀ i ∈ P, 0 < z.val i := by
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
  intro z hz i hi
  obtain ⟨t,ht,y,hy,rfl⟩ := closure_minimal stays closed hz
  refine lt_of_le_of_ne ((model.flow t y).property.1 i) ?_
  intro eq
  exact (positive y hy i hi).ne'
    ((CompletePathSupport.flow_zero_iff B r U model i t ht.1 y).mp eq.symm)

/-- Every complete boundary orbit retaining the prefix throughout its
closure has two resident endpoints. Only smaller resident faces containing
the prefix are needed, and only the restricted strict-gain graph must
be acyclic. The induction follows ProfileABoundaryEndpoints. -/
theorem exists_endpoints_below (B : Interaction) (r U : State)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (P : Hybrid.Face)
    (acyclic : ¬ Cycle (Hybrid.feasible B r) (Hybrid.rate B r) P)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (D : ProfileAAmbientConnections.Patch B r U model)
    (cutoff : ℕ) (available : ∀ s : Fin 64, P ⊆ maskFace s.val →
      (maskFace s.val).card < cutoff → Available B r U model s)
    (path : ℝ → CompactBoxFlow.Box U)
    (complete : ∀ t u, 0 ≤ u → model.flow u (path t) = path (t+u))
    (boundary : ∃ i, (path 0).val i = 0)
    (small : (ProfileAStateSupport.support U (path 0)).card < cutoff)
    (positive : ∀ z ∈ closure (Set.range path), ∀ i ∈ P, 0 < z.val i) :
    ∃ a b, Tendsto path atBot (𝓝ˢ (D.carrier a)) ∧ Tendsto path atTop (𝓝ˢ (D.carrier b)) := by
  classical
  have all : ∀ n : ℕ, ∀ p : ℝ → CompactBoxFlow.Box U,
      (∀ t u, 0 ≤ u → model.flow u (p t) = p (t+u)) →
      (ProfileAStateSupport.support U (p 0)).card = n →
      (∃ i, (p 0).val i = 0) → n < cutoff →
      (∀ z ∈ closure (Set.range p), ∀ i ∈ P, 0 < z.val i) →
      ∃ a b, Tendsto p atBot (𝓝ˢ (D.carrier a)) ∧ Tendsto p atTop (𝓝ˢ (D.carrier b)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p comp cardinal hboundary below pos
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
      have inc : P ⊆ maskFace s.val := by
        intro i hi
        by_contra absent
        exact (pos (p 0) (subset_closure ⟨0,rfl⟩) i hi).ne' ((exact 0).2 i absent)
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
        have posA : ∀ y ∈ A, ∀ i ∈ P, 0 < y.val i := by
          intro y hy
          obtain ⟨times,hreturns⟩ := returns y hy
          have mem : y ∈ closure (Set.range p) :=
            isClosed_closure.mem_of_tendsto hreturns
              (Eventually.of_forall (fun k => subset_closure ⟨times k,rfl⟩))
          exact pos y mem
        apply Core.exists_core_of_patch B r U principal model D A
          hAc hAn hAi hAchain P posA acyclic
        intro orbit orbit_complete hstart
        have lower := ProfileAStateSupport.support_card_lt_of_not_exact U (orbit 0) s
          (absent (orbit 0) hstart) (noInterior (orbit 0) hstart)
        rw [hscard] at lower
        exact ih _ lower orbit orbit_complete rfl
          ⟨omitted,absent (orbit 0) hstart omitted omitted_absent⟩ (lt_trans lower below)
          (positive_on_path_closure B r U model P A hAc hAi posA orbit orbit_complete hstart)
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
  exact all _ path complete rfl boundary small positive

/-- A sampled compact boundary chain below the cutoff lies in one resident
core. Prefix positivity is needed only on the sampled set. -/
theorem core_of_small_set (B : Interaction) (r U : State)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (P : Hybrid.Face)
    (acyclic : ¬ Cycle (Hybrid.feasible B r) (Hybrid.rate B r) P)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (D : ProfileAAmbientConnections.Patch B r U model)
    (cutoff : ℕ) (available : ∀ s : Fin 64, P ⊆ maskFace s.val →
      (maskFace s.val).card < cutoff → Available B r U model s)
    (A : Set (CompactBoxFlow.Box U)) (compact : IsCompact A)
    (nonempty : A.Nonempty) (invariant : model.flow 1 '' A = A)
    (chain : CompactChainLimits.InternallyChainTransitive (model.flow 1) A)
    (positive : ∀ z ∈ A, ∀ i ∈ P, 0 < z.val i)
    (boundary : ∀ z ∈ A, ∃ i, z.val i = 0)
    (small : ∀ z ∈ A, (ProfileAStateSupport.support U z).card < cutoff) :
    ∃ s : Fin 64, A ⊆ D.carrier s := by
  apply Core.exists_core_of_patch B r U principal model D A
    compact nonempty invariant chain P positive acyclic
  intro path complete start
  exact exists_endpoints_below B r U principal P acyclic model D cutoff available path complete
    (boundary _ start) (small _ start)
    (positive_on_path_closure B r U model P A compact invariant positive path complete start)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``positive_on_path_closure, ``exists_endpoints_below, ``core_of_small_set] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid
