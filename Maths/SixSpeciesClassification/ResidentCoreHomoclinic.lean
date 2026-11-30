import Maths.SixSpeciesClassification.ResidentCoreConnection

/-! A complete trajectory approaching the same resident core in both time
directions has no additional species. The global resident floor and the
zero formal-rate conditions are both derived, not supplied. -/

open Set Filter Function Topology

namespace Maths.SixSpeciesClassification.ResidentCoreHomoclinic
open ProfileARealization PositiveEquilibriumNormalization ProfileAFormalFaces
  ActualCorrectedProduct ResidentCoreEndpoint ResidentCoreConnection
noncomputable section

private theorem floor_of_two_limits {X : Type*} [TopologicalSpace X]
    (V : X → ℝ) (hV : Continuous V) (M : Set X) (hM : IsCompact M)
    (resident : ∀ z ∈ M, 0 < V z) (path : ℝ → X)
    (hpath : Continuous (V ∘ path)) (positive : ∀ t, 0 < V (path t))
    (past : Tendsto path atBot (𝓝ˢ M)) (future : Tendsto path atTop (𝓝ˢ M)) :
    ∃ d > (0:ℝ), ∀ t, d ≤ V (path t) := by
  obtain ⟨c,hc,hcM⟩ := hM.exists_forall_le' hV.continuousOn resident
  have near : {z | c/2 < V z} ∈ 𝓝ˢ M :=
    (isOpen_lt continuous_const hV).mem_nhdsSet.mpr (by
      intro z hz
      have h := hcM z hz
      change c/2 < V z
      linarith)
  obtain ⟨a,ha⟩ := eventually_atBot.mp (past.eventually near)
  obtain ⟨b,hb⟩ := eventually_atTop.mp (future.eventually near)
  obtain ⟨e,he,heI⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_forall_le'
    hpath.continuousOn (fun t _ => positive t)
  refine ⟨min (c/2) e,lt_min (half_pos hc) he,fun t => ?_⟩
  by_cases hta : t ≤ a
  · exact (min_le_left _ _).trans (ha t hta).le
  by_cases hbt : b ≤ t
  · exact (min_le_left _ _).trans (hb t hbt).le
  exact (min_le_right _ _).trans (heI t ⟨(lt_of_not_ge hta).le,(lt_of_not_ge hbt).le⟩)

/-- Complete bounded connections returning to one exact resident core
cannot contain additional species, including zero-invasion-rate species.
They may still move nontrivially within the resident face itself. -/
theorem no_outsider_homoclinic_of_principal (B : Interaction) (r U : State) (hB : PrincipalGrowth.PrincipalPositive 6 (-B))
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (I : Face) (M : Set (CompactBoxFlow.Box U)) (hM : IsCompact M)
    (keep : ∀ t ≥ 0, Set.MapsTo (model.flow t) M M)
    (resident : ∀ z ∈ M, ∀ i ∈ I, 0 < z.val i)
    (absent : ∀ z ∈ M, ∀ i ∉ I, z.val i = 0)
    (path : ℝ → CompactBoxFlow.Box U)
    (complete : ∀ t s, 0 ≤ s → model.flow s (path t) = path (t+s))
    (past : Tendsto path atBot (𝓝ˢ M)) (future : Tendsto path atTop (𝓝ˢ M)) :
    ∀ t k, k ∉ I → (path t).val k = 0 := by
  classical
  have ode := ProfileAResidentIsolationFlow.complete_path_ode B r U model path complete
  have hp := continuous_path B r (fun t => (path t).val) ode
  have perSpecies (i : Fin 6) : ∃ d > (0:ℝ), ∀ t, i ∈ I → d ≤ (path t).val i := by
    by_cases hi : i ∈ I
    · obtain ⟨d,hd,h⟩ := floor_of_two_limits (fun z : CompactBoxFlow.Box U => z.val i)
        (ProfileACompactFlow.populations U i).continuous M hM
        (fun z hz => resident z hz i hi) path ((continuous_apply i).comp hp)
        (positive_of_resident_limit B r U model path complete past i
          (fun z hz => resident z hz i hi)) past future
      exact ⟨d,hd,fun t _ => h t⟩
    · exact ⟨1,zero_lt_one,fun _ hit => (hi hit).elim⟩
  choose ds hds floors using perSpecies
  obtain ⟨d,hd,below⟩ := (isCompact_univ : IsCompact (Set.univ : Set (Fin 6))).exists_forall_le'
    (continuous_of_discreteTopology : Continuous ds).continuousOn (fun i _ => hds i)
  have rates (i : Fin 6) (_ : i ∉ I) (hi : 0 < (path 0).val i) : formalRate B r I i = 0 := by
    exact le_antisymm
      (forward_rate_nonpositive_of_principal B r U hB model I M hM keep resident absent path complete future i hi)
      (backward_rate_nonnegative_of_principal B r U hB model I M hM keep resident absent path complete past i hi)
  exact no_zero_rate_outsiders_of_principal B r hB I d hd U (fun t => (path t).val) ode
    (fun t i => ⟨(path t).property.1 i,(path t).property.2 i⟩)
    (fun t i hi => (below i (Set.mem_univ i)).trans (floors i t hi)) rates

theorem no_outsider_homoclinic (B : Interaction) (r U : State) (hB : RealizesCanonical B)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (I : Face) (M : Set (CompactBoxFlow.Box U)) (hM : IsCompact M)
    (keep : ∀ t ≥ 0, Set.MapsTo (model.flow t) M M)
    (resident : ∀ z ∈ M, ∀ i ∈ I, 0 < z.val i)
    (absent : ∀ z ∈ M, ∀ i ∉ I, z.val i = 0)
    (path : ℝ → CompactBoxFlow.Box U)
    (complete : ∀ t s, 0 ≤ s → model.flow s (path t) = path (t+s))
    (past : Tendsto path atBot (𝓝ˢ M)) (future : Tendsto path atTop (𝓝ˢ M)) :
    ∀ t k, k ∉ I → (path t).val k = 0 :=
  no_outsider_homoclinic_of_principal B r U (ProfileAPrincipalMinors.original_principal_positive B hB)
    model I M hM keep resident absent path complete past future

end
end Maths.SixSpeciesClassification.ResidentCoreHomoclinic
