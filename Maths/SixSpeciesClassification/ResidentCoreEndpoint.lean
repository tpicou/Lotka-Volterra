import Maths.SixSpeciesClassification.ProfileAResidentIsolationFlow
import Maths.SixSpeciesClassification.CompleteOrbitEndpoint
import Maths.SixSpeciesClassification.InvariantAverage

/-! Actual weak endpoint signs for compact invariant resident sets.
The signed finite-time blocks are derived from invariant probability means;
neither a block certificate nor an averaged-rate assumption is an input. -/

open Set Filter Function Topology MeasureTheory
open scoped BoundedContinuousFunction

namespace Maths.SixSpeciesClassification.ResidentCoreEndpoint
open ProfileARealization PositiveEquilibriumNormalization ProfileAFormalFaces
  ResidentMeanBridge ActualCorrectedProduct
noncomputable section

def restricted {B : Interaction} {r U : State}
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (M : Set (CompactBoxFlow.Box U))
    (keep : ∀ t ≥ 0, Set.MapsTo (model.flow t) M M) : ℝ → M → M :=
  fun t z => ⟨model.flow (max t 0) z.val, keep _ (le_max_right _ _) z.property⟩

private theorem restricted_continuous {B : Interaction} {r U : State}
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (M : Set (CompactBoxFlow.Box U))
    (keep : ∀ t ≥ 0, Set.MapsTo (model.flow t) M M) :
    Continuous (Function.uncurry (restricted model M keep)) := by
  apply Continuous.subtype_mk
  exact model.continuous.comp ((continuous_fst.max continuous_const).prodMk
    (continuous_subtype_val.comp continuous_snd))

private theorem restricted_add {B : Interaction} {r U : State}
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (M : Set (CompactBoxFlow.Box U))
    (keep : ∀ t ≥ 0, Set.MapsTo (model.flow t) M M) :
    ∀ s ≥ 0, ∀ t ≥ 0, ∀ z, restricted model M keep s (restricted model M keep t z) =
      restricted model M keep (t+s) z := by
  intro s hs t ht z
  apply Subtype.ext
  change model.flow (max s 0) (model.flow (max t 0) z.val) =
    model.flow (max (t+s) 0) z.val
  rw [max_eq_left hs,max_eq_left ht,max_eq_left (add_nonneg ht hs)]
  exact model.add s hs t ht z.val

/-- The exact original-coordinate growth observable on the actual box. -/
def rate (B : Interaction) (r U : State) (i : Fin 6) : CompactBoxFlow.Box U →ᵇ ℝ :=
  rateFunction B r (ProfileACompactFlow.populations U) i

/-- Any invariant probability on a compact exact resident set has the
literal formal face as its population mean, and hence literal formal rates. -/
theorem invariant_rate_of_principal (B : Interaction) (r U : State) (hB : PrincipalGrowth.PrincipalPositive 6 (-B))
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (S : Face) (M : Set (CompactBoxFlow.Box U)) (hM : IsCompact M)
    (keep : ∀ t ≥ 0, Set.MapsTo (model.flow t) M M)
    (resident : ∀ z ∈ M, ∀ i ∈ S, 0 < z.val i)
    (absent : ∀ z ∈ M, ∀ i ∉ S, z.val i = 0)
    (μ : ProbabilityMeasure M)
    (hinv : ∀ t ≥ 0, MeasurePreserving (restricted model M keep t) μ μ)
    (i : Fin 6) :
    (∫ z : M, rate B r U i z.val ∂(μ : Measure M)) = formalRate B r S i := by
  let : CompactSpace M := isCompact_iff_compactSpace.mp hM
  let v : Fin 6 → M →ᵇ ℝ := fun j => (ProfileACompactFlow.populations U j).compContinuous
    ⟨Subtype.val,continuous_subtype_val⟩
  let F := restricted model M keep
  have h0 : ∀ z, F 0 z = z := by
    intro z
    apply Subtype.ext
    simp only [F,restricted,max_self,model.zero]
  have ode : ∀ j z, ∀ t ∈ Ioo (0:ℝ) 1,
      HasDerivAt (fun s => v j (F s z))
        (v j (F t z)*affineGrowth B r (fun k => v k (F t z)) j) t := by
    intro j z t ht
    have eqnear : (fun s => v j (F s z)) =ᶠ[𝓝 t]
        (fun s => ProfileACompactFlow.populations U j (model.flow s z.val)) := by
      filter_upwards [eventually_gt_nhds ht.1] with s hs
      change ProfileACompactFlow.populations U j (model.flow (max s 0) z.val) = _
      rw [max_eq_left hs.le]
    have hd := (ProfileACompactFlow.populations_ode B r U model j z.val t ht.1).congr_of_eventuallyEq eqnear
    simpa only [v,F,restricted,BoundedContinuousFunction.compContinuous_apply,
      ContinuousMap.coe_mk,max_eq_left ht.1.le] using hd
  have hm := physical_mean_equilibrium μ F (restricted_continuous model M keep) h0
    (fun t ht => hinv t ht.1) B r v (fun j => j ∈ S)
    (fun j hj z => resident z.val z.property j hj)
    (fun j hj z => absent z.val z.property j hj)
    (fun j _ => ode j)
  have hu : meanState μ v = formalFace B r S :=
    formalFace_unique_of_principal B r hB S (meanState μ v) hm.2 (fun j hj => (hm.1 j hj).2)
  have hg := growth_at_mean μ B r v i
  rw [hu] at hg
  exact hg.symm

theorem invariant_rate (B : Interaction) (r U : State) (hB : RealizesCanonical B)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (S : Face) (M : Set (CompactBoxFlow.Box U)) (hM : IsCompact M)
    (keep : ∀ t ≥ 0, Set.MapsTo (model.flow t) M M)
    (resident : ∀ z ∈ M, ∀ i ∈ S, 0 < z.val i)
    (absent : ∀ z ∈ M, ∀ i ∉ S, z.val i = 0)
    (μ : ProbabilityMeasure M)
    (hinv : ∀ t ≥ 0, MeasurePreserving (restricted model M keep t) μ μ)
    (i : Fin 6) :
    (∫ z : M, rate B r U i z.val ∂(μ : Measure M)) = formalRate B r S i :=
  invariant_rate_of_principal B r U (ProfileAPrincipalMinors.original_principal_positive B hB) model S M
    hM keep resident absent μ hinv i

/-- Negative formal rate gives an actual uniform negative time block on
the resident set. Forward invariance and resident equations suffice. -/
theorem negative_block_of_principal (B : Interaction) (r U : State) (hB : PrincipalGrowth.PrincipalPositive 6 (-B))
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (S : Face) (M : Set (CompactBoxFlow.Box U)) (hM : IsCompact M)
    (keep : ∀ t ≥ 0, Set.MapsTo (model.flow t) M M)
    (resident : ∀ z ∈ M, ∀ i ∈ S, 0 < z.val i)
    (absent : ∀ z ∈ M, ∀ i ∉ S, z.val i = 0)
    (i : Fin 6) (hi : formalRate B r S i < 0) :
    ∃ T > (0:ℝ), ∀ z ∈ M, (∫ t in (0:ℝ)..T, rate B r U i (model.flow t z)) < 0 := by
  let : CompactSpace M := isCompact_iff_compactSpace.mp hM
  let F := restricted model M keep
  let g : M →ᵇ ℝ := (rate B r U i).compContinuous ⟨Subtype.val,continuous_subtype_val⟩
  have hF := restricted_continuous model M keep
  obtain ⟨T,hT,h⟩ := TimeAverage.exists_negative_block F
    (fun z => hF.comp (continuous_id.prodMk continuous_const))
    (fun t _ => hF.comp (continuous_const.prodMk continuous_id))
    (restricted_add model M keep) g 0 (by
      intro μ hm
      change (∫ z : M, rate B r U i z.val ∂(μ : Measure M)) < 0
      rw [invariant_rate_of_principal B r U hB model S M hM keep resident absent μ hm i]
      exact hi)
  refine ⟨T,hT,fun z hz => ?_⟩
  have heq : (∫ t in (0:ℝ)..T, g (F t ⟨z,hz⟩)) =
      ∫ t in (0:ℝ)..T, rate B r U i (model.flow t z) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht0 : 0 ≤ t := (Set.uIcc_of_le hT.le ▸ ht).1
    change rate B r U i (model.flow (max t 0) z) = _
    rw [max_eq_left ht0]
  rw [← heq]
  exact h ⟨z,hz⟩

theorem negative_block (B : Interaction) (r U : State) (hB : RealizesCanonical B)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (S : Face) (M : Set (CompactBoxFlow.Box U)) (hM : IsCompact M)
    (keep : ∀ t ≥ 0, Set.MapsTo (model.flow t) M M)
    (resident : ∀ z ∈ M, ∀ i ∈ S, 0 < z.val i)
    (absent : ∀ z ∈ M, ∀ i ∉ S, z.val i = 0)
    (i : Fin 6) (hi : formalRate B r S i < 0) :
    ∃ T > (0:ℝ), ∀ z ∈ M, (∫ t in (0:ℝ)..T, rate B r U i (model.flow t z)) < 0 :=
  negative_block_of_principal B r U (ProfileAPrincipalMinors.original_principal_positive B hB) model S M
    hM keep resident absent i hi

/-- Positive formal rate gives an actual uniform positive time block. -/
theorem positive_block_of_principal (B : Interaction) (r U : State) (hB : PrincipalGrowth.PrincipalPositive 6 (-B))
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (S : Face) (M : Set (CompactBoxFlow.Box U)) (hM : IsCompact M)
    (keep : ∀ t ≥ 0, Set.MapsTo (model.flow t) M M)
    (resident : ∀ z ∈ M, ∀ i ∈ S, 0 < z.val i)
    (absent : ∀ z ∈ M, ∀ i ∉ S, z.val i = 0)
    (i : Fin 6) (hi : 0 < formalRate B r S i) :
    ∃ T > (0:ℝ), ∀ z ∈ M, 0 < (∫ t in (0:ℝ)..T, rate B r U i (model.flow t z)) := by
  let : CompactSpace M := isCompact_iff_compactSpace.mp hM
  let F := restricted model M keep
  let g : M →ᵇ ℝ := (rate B r U i).compContinuous ⟨Subtype.val,continuous_subtype_val⟩
  have hF := restricted_continuous model M keep
  obtain ⟨T,hT,h⟩ := BoundaryRepulsion.exists_positive_block F
    (fun z => hF.comp (continuous_id.prodMk continuous_const))
    (fun t _ => hF.comp (continuous_const.prodMk continuous_id))
    (restricted_add model M keep) g 0 (by
      intro μ hm
      change 0 < (∫ z : M, rate B r U i z.val ∂(μ : Measure M))
      rw [invariant_rate_of_principal B r U hB model S M hM keep resident absent μ hm i]
      exact hi)
  refine ⟨T,hT,fun z hz => ?_⟩
  have heq : (∫ t in (0:ℝ)..T, g (F t ⟨z,hz⟩)) =
      ∫ t in (0:ℝ)..T, rate B r U i (model.flow t z) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht0 : 0 ≤ t := (Set.uIcc_of_le hT.le ▸ ht).1
    change rate B r U i (model.flow (max t 0) z) = _
    rw [max_eq_left ht0]
  rw [← heq]
  exact h ⟨z,hz⟩

theorem positive_block (B : Interaction) (r U : State) (hB : RealizesCanonical B)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (S : Face) (M : Set (CompactBoxFlow.Box U)) (hM : IsCompact M)
    (keep : ∀ t ≥ 0, Set.MapsTo (model.flow t) M M)
    (resident : ∀ z ∈ M, ∀ i ∈ S, 0 < z.val i)
    (absent : ∀ z ∈ M, ∀ i ∉ S, z.val i = 0)
    (i : Fin 6) (hi : 0 < formalRate B r S i) :
    ∃ T > (0:ℝ), ∀ z ∈ M, 0 < (∫ t in (0:ℝ)..T, rate B r U i (model.flow t z)) :=
  positive_block_of_principal B r U (ProfileAPrincipalMinors.original_principal_positive B hB) model S M
    hM keep resident absent i hi

private theorem evolution (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U) (i : Fin 6) :
    ∀ t ≥ 0, ∀ z, (model.flow t z).val i = z.val i *
      Real.exp (∫ s in (0:ℝ)..t, rate B r U i (model.flow s z)) := by
  intro t ht z
  have path : Continuous fun s => ProfileACompactFlow.populations U i (model.flow s z) :=
    (ProfileACompactFlow.populations U i).continuous.comp
      (model.continuous.comp (continuous_id.prodMk continuous_const))
  have hg : Continuous fun s => rate B r U i (model.flow s z) :=
    (rate B r U i).continuous.comp
      (model.continuous.comp (continuous_id.prodMk continuous_const))
  have he := TerminalTrap.coordinate_evolution _ _ path hg ht
    (fun s hs => ProfileACompactFlow.populations_ode B r U model i z s hs.1)
  rw [model.zero] at he
  exact he

/-- A positive species on a complete trajectory has nonnegative formal
growth at any resident core approached in the past. -/
theorem backward_rate_nonnegative_of_principal (B : Interaction) (r U : State) (hB : PrincipalGrowth.PrincipalPositive 6 (-B))
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (S : Face) (M : Set (CompactBoxFlow.Box U)) (hM : IsCompact M)
    (keep : ∀ t ≥ 0, Set.MapsTo (model.flow t) M M)
    (resident : ∀ z ∈ M, ∀ i ∈ S, 0 < z.val i)
    (absent : ∀ z ∈ M, ∀ i ∉ S, z.val i = 0)
    (path : ℝ → CompactBoxFlow.Box U)
    (complete : ∀ t s, 0 ≤ s → model.flow s (path t) = path (t+s))
    (approach : Tendsto path atBot (𝓝ˢ M))
    (i : Fin 6) (positive : 0 < (path 0).val i) : 0 ≤ formalRate B r S i := by
  by_contra hn
  obtain ⟨T,hT,block⟩ := negative_block_of_principal B r U hB model S M hM keep resident absent i
    (lt_of_not_ge hn)
  have ode := ProfileAResidentIsolationFlow.complete_path_ode B r U model path complete
  have pos := coordinate_positive B r (fun t => (path t).val) ode
    (fun t j => (path t).property.1 j) i positive
  exact CompleteOrbitEndpoint.not_tendsto_backward_of_negative_block model.flow model.continuous
    (fun z => z.val i) (ProfileACompactFlow.populations U i).continuous (rate B r U i)
    (evolution B r U model i) hM hT block path (fun t => complete t T hT.le) pos approach

theorem backward_rate_nonnegative (B : Interaction) (r U : State) (hB : RealizesCanonical B)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (S : Face) (M : Set (CompactBoxFlow.Box U)) (hM : IsCompact M)
    (keep : ∀ t ≥ 0, Set.MapsTo (model.flow t) M M)
    (resident : ∀ z ∈ M, ∀ i ∈ S, 0 < z.val i)
    (absent : ∀ z ∈ M, ∀ i ∉ S, z.val i = 0)
    (path : ℝ → CompactBoxFlow.Box U)
    (complete : ∀ t s, 0 ≤ s → model.flow s (path t) = path (t+s))
    (approach : Tendsto path atBot (𝓝ˢ M))
    (i : Fin 6) (positive : 0 < (path 0).val i) : 0 ≤ formalRate B r S i :=
  backward_rate_nonnegative_of_principal B r U (ProfileAPrincipalMinors.original_principal_positive B hB)
    model S M hM keep resident absent path complete approach i positive

/-- A positive species on a complete trajectory has nonpositive formal
growth at any resident core approached in the future. -/
theorem forward_rate_nonpositive_of_principal (B : Interaction) (r U : State) (hB : PrincipalGrowth.PrincipalPositive 6 (-B))
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (S : Face) (M : Set (CompactBoxFlow.Box U)) (hM : IsCompact M)
    (keep : ∀ t ≥ 0, Set.MapsTo (model.flow t) M M)
    (resident : ∀ z ∈ M, ∀ i ∈ S, 0 < z.val i)
    (absent : ∀ z ∈ M, ∀ i ∉ S, z.val i = 0)
    (path : ℝ → CompactBoxFlow.Box U)
    (complete : ∀ t s, 0 ≤ s → model.flow s (path t) = path (t+s))
    (approach : Tendsto path atTop (𝓝ˢ M))
    (i : Fin 6) (positive : 0 < (path 0).val i) : formalRate B r S i ≤ 0 := by
  by_contra hn
  obtain ⟨T,hT,block⟩ := positive_block_of_principal B r U hB model S M hM keep resident absent i
    (lt_of_not_ge hn)
  apply LocalBoundaryRepulsion.not_tendsto_of_positive_block model.flow model.continuous
    model.zero model.add (fun z => z.val i) (ProfileACompactFlow.populations U i).continuous
    (rate B r U i) (evolution B r U model i) hM hT block (path 0) positive
  apply approach.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simpa only [zero_add] using (complete 0 t ht).symm

theorem forward_rate_nonpositive (B : Interaction) (r U : State) (hB : RealizesCanonical B)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (S : Face) (M : Set (CompactBoxFlow.Box U)) (hM : IsCompact M)
    (keep : ∀ t ≥ 0, Set.MapsTo (model.flow t) M M)
    (resident : ∀ z ∈ M, ∀ i ∈ S, 0 < z.val i)
    (absent : ∀ z ∈ M, ∀ i ∉ S, z.val i = 0)
    (path : ℝ → CompactBoxFlow.Box U)
    (complete : ∀ t s, 0 ≤ s → model.flow s (path t) = path (t+s))
    (approach : Tendsto path atTop (𝓝ˢ M))
    (i : Fin 6) (positive : 0 < (path 0).val i) : formalRate B r S i ≤ 0 :=
  forward_rate_nonpositive_of_principal B r U (ProfileAPrincipalMinors.original_principal_positive B hB)
    model S M hM keep resident absent path complete approach i positive

end
end Maths.SixSpeciesClassification.ResidentCoreEndpoint
