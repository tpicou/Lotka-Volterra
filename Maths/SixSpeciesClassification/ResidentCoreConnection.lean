import Maths.SixSpeciesClassification.ResidentCoreEndpoint

/-! Actual connections obey weak invasion-graph signs. Complete trajectories
with only zero-rate outsiders are excluded globally on a resident floor. -/

open Set Filter Function Topology

namespace Maths.SixSpeciesClassification.ResidentCoreConnection
open ProfileARealization PositiveEquilibriumNormalization ProfileAFormalFaces
  ActualCorrectedProduct CorrectedGrowth ResidentCoreEndpoint
noncomputable section

/-- A coordinate present on an approached resident core is positive at
every point of the complete trajectory, by exact support preservation. -/
theorem positive_of_resident_limit (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (path : ℝ → CompactBoxFlow.Box U)
    (complete : ∀ t s, 0 ≤ s → model.flow s (path t) = path (t+s))
    {l : Filter ℝ} [l.NeBot] {M : Set (CompactBoxFlow.Box U)}
    (approach : Tendsto path l (𝓝ˢ M)) (i : Fin 6)
    (resident : ∀ z ∈ M, 0 < z.val i) : ∀ t, 0 < (path t).val i := by
  have near : {z : CompactBoxFlow.Box U | 0 < z.val i} ∈ 𝓝ˢ M :=
    (isOpen_lt continuous_const (ProfileACompactFlow.populations U i).continuous).mem_nhdsSet.mpr resident
  obtain ⟨s,hs⟩ := (approach.eventually near).exists
  have ode := ProfileAResidentIsolationFlow.complete_path_ode B r U model path complete
  have initial : 0 < (path 0).val i := by
    apply lt_of_le_of_ne ((path 0).property.1 i)
    intro hz
    have he := (coordinate_zero_iff B r (fun t => (path t).val) ode i s 0).mpr hz.symm
    exact hs.ne' he
  exact coordinate_positive B r (fun t => (path t).val) ode
    (fun t j => (path t).property.1 j) i initial

/-- Endpoint resident supports supply the positivity premises internally;
gained species have nonnegative source rates and lost species nonpositive
target rates in the original coordinates. -/
theorem weak_edge_of_principal (B : Interaction) (r U : State) (hB : PrincipalGrowth.PrincipalPositive 6 (-B))
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (S T : Face) (M N : Set (CompactBoxFlow.Box U))
    (hM : IsCompact M) (hN : IsCompact N)
    (keepM : ∀ t ≥ 0, Set.MapsTo (model.flow t) M M)
    (keepN : ∀ t ≥ 0, Set.MapsTo (model.flow t) N N)
    (residentM : ∀ z ∈ M, ∀ i ∈ S, 0 < z.val i)
    (residentN : ∀ z ∈ N, ∀ i ∈ T, 0 < z.val i)
    (absentM : ∀ z ∈ M, ∀ i ∉ S, z.val i = 0)
    (absentN : ∀ z ∈ N, ∀ i ∉ T, z.val i = 0)
    (path : ℝ → CompactBoxFlow.Box U)
    (complete : ∀ t s, 0 ≤ s → model.flow s (path t) = path (t+s))
    (past : Tendsto path atBot (𝓝ˢ M)) (future : Tendsto path atTop (𝓝ˢ N)) :
    (∀ i ∈ T, i ∉ S → 0 ≤ formalRate B r S i) ∧
    (∀ i ∈ S, i ∉ T → formalRate B r T i ≤ 0) := by
  constructor
  · intro i hi _
    exact backward_rate_nonnegative_of_principal B r U hB model S M hM keepM residentM absentM
      path complete past i (positive_of_resident_limit B r U model path complete future i
        (fun z hz => residentN z hz i hi) 0)
  · intro i hi _
    exact forward_rate_nonpositive_of_principal B r U hB model T N hN keepN residentN absentN
      path complete future i (positive_of_resident_limit B r U model path complete past i
        (fun z hz => residentM z hz i hi) 0)

theorem weak_edge (B : Interaction) (r U : State) (hB : RealizesCanonical B)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (S T : Face) (M N : Set (CompactBoxFlow.Box U))
    (hM : IsCompact M) (hN : IsCompact N)
    (keepM : ∀ t ≥ 0, Set.MapsTo (model.flow t) M M)
    (keepN : ∀ t ≥ 0, Set.MapsTo (model.flow t) N N)
    (residentM : ∀ z ∈ M, ∀ i ∈ S, 0 < z.val i)
    (residentN : ∀ z ∈ N, ∀ i ∈ T, 0 < z.val i)
    (absentM : ∀ z ∈ M, ∀ i ∉ S, z.val i = 0)
    (absentN : ∀ z ∈ N, ∀ i ∉ T, z.val i = 0)
    (path : ℝ → CompactBoxFlow.Box U)
    (complete : ∀ t s, 0 ≤ s → model.flow s (path t) = path (t+s))
    (past : Tendsto path atBot (𝓝ˢ M)) (future : Tendsto path atTop (𝓝ˢ N)) :
    (∀ i ∈ T, i ∉ S → 0 ≤ formalRate B r S i) ∧
    (∀ i ∈ S, i ∉ T → formalRate B r T i ≤ 0) :=
  weak_edge_of_principal B r U (ProfileAPrincipalMinors.original_principal_positive B hB) model S T M N hM
    hN keepM keepN residentM residentN absentM absentN path complete past future

/-- Removing formal rates from the intrinsic vector leaves the selected
formal population unchanged and makes every formal growth rate zero. -/
theorem centered_formal_rates_of_principal (B : Interaction) (r : State) (hB : PrincipalGrowth.PrincipalPositive 6 (-B))
    (I : Face) :
    formalFace B (fun i => r i-formalRate B r I i) I = formalFace B r I ∧
    ∀ i, formalRate B (fun j => r j-formalRate B r I j) I i = 0 := by
  let r' := fun i => r i-formalRate B r I i
  have he : formalFace B r I = formalFace B r' I := by
    apply formalFace_unique_of_principal B r' hB I (formalFace B r I)
    · exact formalFace_absent B r I
    · intro i hi
      have hr := formalRate_resident_of_principal B r hB I i hi
      change r i-formalRate B r I i + ∑ j, B i j*formalFace B r I j = 0
      change r i + ∑ j, B i j*formalFace B r I j = 0 at hr
      dsimp [formalRate,growth]
      ring
  refine ⟨he.symm,fun i => ?_⟩
  change growth B r' (formalFace B r' I) i = 0
  rw [← he]
  dsimp [growth,r',formalRate]
  ring

theorem centered_formal_rates (B : Interaction) (r : State) (hB : RealizesCanonical B)
    (I : Face) :
    formalFace B (fun i => r i-formalRate B r I i) I = formalFace B r I ∧
    ∀ i, formalRate B (fun j => r j-formalRate B r I j) I i = 0 :=
  centered_formal_rates_of_principal B r (ProfileAPrincipalMinors.original_principal_positive B hB) I

/-- Global zero-rate exclusion. No small outsider cap is imposed: if every
present outsider has zero formal rate and residents remain uniformly
positive, a bounded complete LV trajectory contains no outsiders. -/
theorem no_zero_rate_outsiders_of_principal (B : Interaction) (r : State) (hB : PrincipalGrowth.PrincipalPositive 6 (-B))
    (I : Face) (d : ℝ) (hd : 0 < d) (upper : State) (x : ℝ → State)
    (ode : CompleteLV B r x)
    (bounded : ∀ t i, 0 ≤ x t i ∧ x t i ≤ upper i)
    (floor : ∀ t j, j ∈ I → d ≤ x t j)
    (rates : ∀ i, i ∉ I → 0 < x 0 i → formalRate B r I i = 0) :
    ∀ t k, k ∉ I → x t k = 0 := by
  classical
  let r' := fun i => r i-formalRate B r I i
  have annihilate (t : ℝ) (i : Fin 6) : x t i * formalRate B r I i = 0 := by
    by_cases hi : i ∈ I
    · rw [formalRate_resident_of_principal B r hB I i hi,mul_zero]
    · by_cases hx : 0 < x 0 i
      · rw [rates i hi hx,mul_zero]
      · have hz : x 0 i = 0 := le_antisymm (le_of_not_gt hx) (bounded 0 i).1
        rw [(coordinate_zero_iff B r x ode i t 0).mpr hz,zero_mul]
  have ode' : CompleteLV B r' x := by
    intro i t
    convert ode i t using 1
    dsimp [growth,r']
    have h := annihilate t i
    nlinarith
  let low : State := fun i => if i ∈ I then d else 0
  let X := {z : State // z ∈ Icc low upper}
  let : CompactSpace X := isCompact_iff_compactSpace.mp isCompact_Icc
  have membership (t : ℝ) : x t ∈ Icc low upper := by
    constructor
    · intro i
      by_cases hi : i ∈ I
      · simpa [low,hi] using floor t i hi
      · simpa [low,hi] using (bounded t i).1
    · exact fun i => (bounded t i).2
  have hn (z : X) (i : Fin 6) : 0 ≤ z.val i := by
    have h := z.property.1 i
    by_cases hi : i ∈ I
    · have hz : d ≤ z.val i := by simpa [low,hi] using h
      exact hd.le.trans hz
    · simpa [low,hi] using h
  have hr (z : X) (i : Fin 6) (hi : i ∈ I) : 0 < z.val i := by
    have h : d ≤ z.val i := by simpa [low,hi] using z.property.1 i
    exact hd.trans_le h
  have zero := (centered_formal_rates_of_principal B r hB I).2
  exact ProfileAResidentIsolation.compact_isolation_of_principal B r' hB I
    (fun z : X => z.val) continuous_subtype_val hn hr
    (fun z i => by simp only [r',zero,lt_self_iff_false,false_implies,and_self])
    (fun t => ⟨x t,membership t⟩) ode'

theorem no_zero_rate_outsiders (B : Interaction) (r : State) (hB : RealizesCanonical B)
    (I : Face) (d : ℝ) (hd : 0 < d) (upper : State) (x : ℝ → State)
    (ode : CompleteLV B r x)
    (bounded : ∀ t i, 0 ≤ x t i ∧ x t i ≤ upper i)
    (floor : ∀ t j, j ∈ I → d ≤ x t j)
    (rates : ∀ i, i ∉ I → 0 < x 0 i → formalRate B r I i = 0) :
    ∀ t k, k ∉ I → x t k = 0 :=
  no_zero_rate_outsiders_of_principal B r (ProfileAPrincipalMinors.original_principal_positive B hB) I d
    hd upper x ode bounded floor rates

end
end Maths.SixSpeciesClassification.ResidentCoreConnection
