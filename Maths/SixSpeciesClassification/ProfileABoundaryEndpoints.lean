import Maths.SixSpeciesClassification.ProfileAProperLimitCore
import Maths.SixSpeciesClassification.ProfileAStateSupport
import Maths.SixSpeciesClassification.CompleteOrbitLimitPackage
import Maths.SixSpeciesClassification.InfeasibleResidentReturn

/-! Individual endpoints of every actual complete boundary trajectory,
proved by strong induction on its exact resident support. -/
namespace Maths.SixSpeciesClassification.ProfileABoundaryEndpoints
open Set Filter Function Topology
open ProfileARealization PositiveEquilibriumNormalization ProfileAFormalFaces
  ProfileARowCertificates ProfileACompensationRules ProfileAAmbientResidentCores
noncomputable section

def HasEndpoints (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (D : Data B r U model) (p : ℝ → CompactBoxFlow.Box U) : Prop :=
  ∃ a b : Fin 64, Tendsto p atBot (𝓝ˢ (D a).carrier) ∧
    Tendsto p atTop (𝓝ˢ (D b).carrier)

theorem path_in_core (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (D : Data B r U model) (p : ℝ → CompactBoxFlow.Box U)
    (complete : ∀ t u, 0 ≤ u → model.flow u (p t) = p (t+u))
    (s : Fin 64) (initial : p 0 ∈ (D s).carrier) : ∀ t, p t ∈ (D s).carrier := by
  intro t
  by_cases ht : 0 ≤ t
  · have h := (D s).invariant t ht ▸ mem_image_of_mem (model.flow t) initial
    simpa only [complete 0 t ht,zero_add] using h
  · have hnt : 0 ≤ -t := by linarith
    apply CompactBoxInjective.invariant_preimage (model.flow (-t))
      (CompactBoxInjective.time_injective _ (ProfileACompactFlow.smooth_vectorField B r) U model _ hnt)
      (D s).carrier ((D s).invariant _ hnt)
    simpa only [complete t (-t) hnt,add_neg_cancel] using initial

theorem has_endpoints_of_core (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (D : Data B r U model) (p : ℝ → CompactBoxFlow.Box U)
    (complete : ∀ t u, 0 ≤ u → model.flow u (p t) = p (t+u))
    (s : Fin 64) (initial : p 0 ∈ (D s).carrier) : HasEndpoints B r U model D p := by
  have stays := path_in_core B r U model D p complete s initial
  have approach (l : Filter ℝ) : Tendsto p l (𝓝ˢ (D s).carrier) := by
    apply CompletePathApproach.tendsto_nhdsSet_of_open
    intro O _ hO
    exact Eventually.of_forall (fun t => hO (stays t))
  exact ⟨s,s,approach atBot,approach atTop⟩

/-- A complete boundary orbit below the support cutoff has a resident core at each end. -/
theorem exists_endpoints_below (B : Interaction) (r U : State)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (sinks : ProfileAProperGraphCommon.FacetSinks B r)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (D : ProfileAAmbientConnections.Patch B r U model)
    (cutoff : ℕ) (available : ∀ s : Fin 64, (maskFace s.val).card < cutoff → Available B r U model s)
    (path : ℝ → CompactBoxFlow.Box U)
    (complete : ∀ t u, 0 ≤ u → model.flow u (path t) = path (t+u))
    (boundary : ∃ i, (path 0).val i = 0) (small : (ProfileAStateSupport.support U (path 0)).card < cutoff) :
    ∃ a b, Tendsto path atBot (𝓝ˢ (D.carrier a)) ∧ Tendsto path atTop (𝓝ˢ (D.carrier b)) := by
  classical
  have all : ∀ n : ℕ, ∀ p : ℝ → CompactBoxFlow.Box U,
      (∀ t u, 0 ≤ u → model.flow u (p t) = p (t+u)) →
      (ProfileAStateSupport.support U (p 0)).card = n →
      (∃ i, (p 0).val i = 0) → n < cutoff →
      ∃ a b, Tendsto p atBot (𝓝ˢ (D.carrier a)) ∧ Tendsto p atTop (𝓝ˢ (D.carrier b)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p comp cardinal hboundary below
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
      have ready := available s (hscard ▸ below)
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
        apply ProfileAProperLimitCore.exists_core_of_patch B r U principal sinks model D A
          hAc hAn hAi hAchain omitted (fun y hy => absent y hy omitted omitted_absent)
        intro orbit orbit_complete hstart
        have lower := ProfileAStateSupport.support_card_lt_of_not_exact U (orbit 0) s
          (absent (orbit 0) hstart) (noInterior (orbit 0) hstart)
        rw [hscard] at lower
        exact ih _ lower orbit orbit_complete rfl
          ⟨omitted,absent (orbit 0) hstart omitted omitted_absent⟩ (lt_trans lower below)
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
  exact all _ path complete rfl boundary small

theorem exists_endpoints_of_face_conditions (B : Interaction) (r U : State)
    (conditions : ProfileAResidentPersistence.FaceConditions B r)
    (sinks : ProfileAProperGraphCommon.FacetSinks B r) (hU : ∀ i, 0 < U i)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (D : Data B r U model) (path : ℝ → CompactBoxFlow.Box U)
    (complete : ∀ t u, 0 ≤ u → model.flow u (path t) = path (t+u))
    (boundary : ∃ i, (path 0).val i = 0) : HasEndpoints B r U model D path := by
  let ready := available_of_conditions B r U conditions hU model
  exact exists_endpoints_below B r U conditions.principal sinks model
    (ProfileAAmbientConnections.Patch.of_data D ready) _ (fun s _ => ready s) path complete boundary
    (Nat.lt_succ_self _)

theorem exists_endpoints (B : Interaction) (r q U : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (hU : ∀ i, 0 < U i)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (D : Data B r U model) (path : ℝ → CompactBoxFlow.Box U)
    (complete : ∀ t u, 0 ≤ u → model.flow u (path t) = path (t+u))
    (boundary : ∃ i, (path 0).val i = 0) : HasEndpoints B r U model D path :=
  exists_endpoints_of_face_conditions B r U
    (ProfileAResidentPersistence.canonical_conditions B r q hB hq heq)
    (ProfileAProperGraph.exists_sink B r q hB hq heq) hU model D path complete boundary

end
end Maths.SixSpeciesClassification.ProfileABoundaryEndpoints
