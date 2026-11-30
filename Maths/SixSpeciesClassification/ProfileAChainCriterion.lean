import Maths.SixSpeciesClassification.CompactChainPersistence
import Maths.SixSpeciesClassification.ProfileARealWeights

/-! Original-coefficient permanence from exclusion on actual boundary chain
limits. The finite resident-graph localization remains an explicit obligation. -/
namespace Maths.SixSpeciesClassification.ProfileAChainCriterion
open Maths.Counterexample Set Filter Topology
open ProfileACompactFlow ProfileAPermanenceCriterion
open scoped BoundedContinuousFunction
noncomputable section

def value (U : State) : CompactBoxFlow.Box U → ℝ :=
  RealMonomialPersistence.value (fun _ : Fin 6 => 1) (populations U)

def ChainCondition (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (vectorField B r) U) : Prop :=
  CompactChainPersistence.ExcludesSaturation model.flow (value U) (rates B r U)

theorem value_eq_zero_iff (U : State) (z : CompactBoxFlow.Box U) :
    value U z = 0 ↔ ∃ i, z.val i = 0 :=
  RealMonomialPersistence.value_eq_zero_iff (fun _ : Fin 6 => 1)
    (fun _ => zero_lt_one) (populations U) (populations_nonnegative U) z

theorem compact_coordinate_persistence (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (vectorField B r) U)
    (exclude : ChainCondition B r U model) :
    ∃ d > (0:ℝ), ∀ z : CompactBoxFlow.Box U, (∀ i, 0 < z.val i) →
      ∀ᶠ t : ℝ in atTop, ∀ i, d ≤ (model.flow t z).val i := by
  let p : Fin 6 → ℝ := fun _ => 1
  have hp : ∀ i, 0 < p i := fun _ => zero_lt_one
  let G : CompactBoxFlow.Box U →ᵇ ℝ := ∑ i, p i • rates B r U i
  have hG (z : CompactBoxFlow.Box U) : G z = ∑ i, p i * rates B r U i z := by simp [G]
  have initial (z : CompactBoxFlow.Box U) (hz : 0 < value U z) (i : Fin 6) :
      0 < populations U i z := by
    apply lt_of_le_of_ne (populations_nonnegative U i z)
    intro heq
    have hzero := (value_eq_zero_iff U z).mpr ⟨i,heq.symm⟩
    linarith
  have evolve (t : ℝ) (ht : 0 ≤ t) (z : CompactBoxFlow.Box U) :
      value U (model.flow t z) = value U z *
        Real.exp (∫ s in (0:ℝ)..t, G (model.flow s z)) := by
    simpa only [hG,value,p] using RealMonomialPersistence.evolution model.flow model.continuous
      model.zero p (populations U) (rates B r U) (populations_nonnegative U)
      (by intro i x s hs; exact populations_ode B r U model i x s hs) t ht z
  obtain ⟨η,hη,hbound⟩ := CompactChainPersistence.flow_persistence model.flow
    model.continuous model.zero model.add (populations U) (rates B r U)
    (by intro i z t ht; exact populations_ode B r U model i z t ht)
    (value U) (RealMonomialPersistence.continuous_value p hp (populations U))
    (RealMonomialPersistence.value_nonnegative p (populations U) (populations_nonnegative U))
    initial G evolve exclude
  obtain ⟨d,hd,hcoords⟩ := RealMonomialPersistence.coordinates_of_value p hp
    (populations U) (populations_nonnegative U) hη
  refine ⟨d,hd,fun z hz => ?_⟩
  filter_upwards [hbound z (RealMonomialPersistence.value_positive p (populations U) z hz)]
    with t ht using hcoords _ ht

theorem bounds_of_absorbing_chain_condition (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (vectorField B r) U) (absorbs : Absorbs B r U model)
    (exclude : ChainCondition B r U model) :
    ∃ d > (0:ℝ), ∀ x : ℝ → State, (∀ i, 0 < x 0 i) → Solution B r x →
      ∀ᶠ t : ℝ in atTop, ∀ i, d ≤ x t i ∧ x t i ≤ U i := by
  obtain ⟨d,hd,hbound⟩ := compact_coordinate_persistence B r U model exclude
  refine ⟨d,hd,fun x hx hs => ?_⟩
  obtain ⟨entry,hentry,z,hz,hmatch⟩ := absorbs x hx hs
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hbound z hz)
  refine eventually_atTop.mpr ⟨entry + max R 0,fun t ht i => ?_⟩
  have hs0 : 0 ≤ t-entry := by linarith [le_max_right R 0]
  have hsR : R ≤ t-entry := by linarith [le_max_left R 0]
  have heq := hmatch (t-entry) hs0
  rw [add_sub_cancel] at heq
  rw [heq]
  exact ⟨hR _ hsR i,(model.flow (t-entry) z).property.2 i⟩

/-- The single remaining input is the actual boundary-chain growth condition;
global existence, absorption and all uniform lower/upper bounds are derived. -/
theorem ranked_permanent_of_chain_conditions (B : Interaction) (r : State) (rank : Fin 6 → ℕ)
    (hrank : DissipativeBounds.PositiveRanked B rank) (hdiag : ∀ i, B i i < 0)
    (certificate : ∀ U : State, (∀ i, 0 < U i) →
      ∀ model : CompactBoxFlow.Model (vectorField B r) U, ChainCondition B r U model) :
    Permanent B r := by
  obtain ⟨U,hU,model,absorbs⟩ := exists_ranked_absorbing_model B r rank hrank hdiag
  obtain ⟨d,hd,hbounds⟩ := bounds_of_absorbing_chain_condition B r U model absorbs
    (certificate U hU model)
  let M := max 1 (Finset.univ.sup' Finset.univ_nonempty U)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hUM (i : Fin 6) : U i ≤ M :=
    (Finset.le_sup' U (Finset.mem_univ i)).trans (le_max_right _ _)
  let δ := min d (1/M)
  have hδ : 0 < δ := lt_min hd (div_pos zero_lt_one hM)
  have hδd : δ ≤ d := min_le_left _ _
  have hδM : δ*M ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (min_le_right d (1/M)) hM.le
    simpa only [div_mul_cancel₀ _ hM.ne'] using h
  have hupper : M ≤ 1/δ := (le_div_iff₀ hδ).mpr (by nlinarith)
  refine ⟨δ,hδ,fun x hx hs i ε hε => ?_⟩
  filter_upwards [hbounds x hx hs] with t ht
  constructor
  · linarith [(ht i).1]
  · exact ((ht i).2.trans ((hUM i).trans hupper)).trans (by linarith)

theorem permanent_of_chain_conditions (B : Interaction) (r : State)
    (hB : ProfileARealization.RealizesCanonical B)
    (certificate : ∀ U : State, (∀ i, 0 < U i) →
      ∀ model : CompactBoxFlow.Model (vectorField B r) U, ChainCondition B r U model) :
    Permanent B r :=
  ranked_permanent_of_chain_conditions B r ProfileADissipative.rank
    (ProfileADissipative.realization_positive_ranked B hB)
    (ProfileARealization.diagonal_negative B hB) certificate

end
end Maths.SixSpeciesClassification.ProfileAChainCriterion
