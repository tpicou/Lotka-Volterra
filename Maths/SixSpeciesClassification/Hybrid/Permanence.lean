import Maths.SixSpeciesClassification.Hybrid.Facet
import Maths.SixSpeciesClassification.AdmissiblePrincipal
import Maths.SixSpeciesClassification.PermanenceEquivalence

/-! From absence of the strict hybrid witness to permanence of a realization.
The sign-level version quantifies the witness exclusion over all compatible
matrices and growth vectors with a positive equilibrium. -/
namespace Maths.SixSpeciesClassification.Hybrid
open Maths.Counterexample
open Set Filter MeasureTheory
open ProfileACompactFlow ProfileAAmbientResidentCores ResidentMeanBridge
open ProfileARowCertificates (maskFace)
open ProfileAAmbientConnections (Patch)
open ProfileAFormalFaces (formalFace_unique_of_principal)
open RelayChain.Obstructions (Admissible Embeds)
noncomputable section

def boxPhase (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (vectorField B r) U) :
    Phase B r (CompactBoxFlow.Box U) where
  F := model.flow
  v := populations U
  continuous := model.continuous
  zero := model.zero
  add := model.add
  nn := populations_nonnegative U
  ode := by
    intro i z t ht
    simpa only [rateFunction_apply] using populations_ode B r U model i z t ht

theorem chain_condition (B : Interaction) (r U : State)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (outer : feasible B r Finset.univ)
    (acyclic : ¬ Cycle (feasible B r) (rate B r) (chosen B r))
    (hU : ∀ i, 0 < U i)
    (model : CompactBoxFlow.Model (vectorField B r) U) :
    ProfileAChainCriterion.ChainCondition B r U model := by
  classical
  intro K chain fixed boundary μ inv carry saturated
  let E := boxPhase B r U model
  let D := Patch.of_available B r U hU model
  let A := (K : Set (CompactBoxFlow.Box U))
  have sat (i : Species) (_ : i ∈ (Finset.univ : Face)) :
      (∫ z, rateFunction B r E.v i z ∂(μ : Measure (CompactBoxFlow.Box U))) ≤ 0 := by
    simp only [rateFunction_apply]
    exact saturated i
  have onHull := E.prefix_on_hull principal Finset.univ (Finset.subset_univ _) A
    chain fixed μ inv carry sat
  have positive (z : CompactBoxFlow.Box U) (hz : z ∈ A) :
      ∀ i ∈ chosen B r, 0 < z.val i :=
    onHull z ⟨0,⟨le_rfl,zero_le_one⟩,z,hz,model.zero z⟩
  have missing (z : CompactBoxFlow.Box U) (hz : z ∈ A) : ∃ i, z.val i = 0 :=
    (ProfileAChainCriterion.value_eq_zero_iff U z).mp (boundary hz)
  have proper (z : CompactBoxFlow.Box U) (hz : z ∈ A) :
      ProfileAStateSupport.support U z ⊂ Finset.univ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,?_⟩
    obtain ⟨i,hi⟩ := missing z hz
    intro eq
    have inSupp : i ∈ ProfileAStateSupport.support U z := eq.symm ▸ Finset.mem_univ i
    exact ((ProfileAStateSupport.mem_support U z i).mp inSupp).ne' hi
  obtain ⟨a,only⟩ := core_of_small_set B r U principal (chosen B r) acyclic model D
    (Finset.univ : Face).card
    (fun s inc _ => available_over_prefix B r U principal acyclic hU model s inc)
    A K.isCompact K.nonempty fixed chain positive missing
    (fun z hz => Finset.card_lt_card (proper z hz))
  have onCore : CompactFlowHull.hull model.flow 1 A ⊆ D.carrier a := by
    rintro _ ⟨t,ht,z,hz,rfl⟩
    exact D.invariant a t ht.1 ▸ mem_image_of_mem (model.flow t) (only hz)
  obtain ⟨z,hz⟩ := K.nonempty
  have id := ProfileAStateSupport.exact_support_index U z a (D.exact_support a z (only hz))
  have face := ProfileAStateSupport.index_face U z
  rw [id] at face
  have sub : maskFace a.val ⊂ Finset.univ := by rw [face]; exact proper z hz
  exact E.no_saturated_core principal Finset.univ (maskFace a.val) sub outer μ inv sat
    (carry.mono (fun x hx => D.exact_support a x (onCore hx)))

/-- Only acyclicity above the terminal prefix is needed. The realization
can have cycles on supports missing one or more prefix residents. -/
theorem permanent_of_noHybrid {B : Interaction} (hn : ∀ i, B i i < 0)
    (ha : Admissible (graph B hn)) (r : State)
    (eq : ∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0)
    (none : NoHybrid (feasible B r) (rate B r)) :
    Maths.LotkaVolterra.Permanent B r := by
  have principal := principal_of_admissible hn ha
  obtain ⟨q,hq,hzero⟩ := eq
  have full := formalFace_unique_of_principal B r principal Finset.univ q
    (fun i hi => (hi (Finset.mem_univ i)).elim) (fun i _ => hzero i)
  have outer : feasible B r Finset.univ := by
    intro i _
    rw [← full]
    exact hq i
  obtain ⟨rank,hrank⟩ := positive_rank_of_admissible hn ha
  refine ⟨(admissible_global_bounds hn ha r).1, (permanent_iff_eventual_box B r).mp ?_⟩
  apply ProfileAChainCriterion.ranked_permanent_of_chain_conditions B r rank hrank hn
  intro U hU model
  exact chain_condition B r U principal outer (terminal_acyclic _ _ none) hU model

/-- A sign-pattern result with the remaining real-arithmetic obligation
shown explicitly. The marked family and its blockers use a single B and r. -/
theorem qualitative_of_no_marked {A : Interaction} (hn : ∀ i, A i i < 0)
    (ha : Admissible (graph A hn))
    (exclude : ∀ B : Interaction, Maths.LotkaVolterra.SameSigns B A →
      ∀ r : State, (∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0) →
        ¬ ∃ P, Blocked (feasible B r) (rate B r) P ∧ Marked (feasible B r) (rate B r) P) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  intro B signs r eq
  have hb i := (signs i i).1.mpr (hn i)
  have sub : Embeds (graph B hb) (graph A hn) :=
    ⟨Function.Embedding.refl _, fun i j _ => ⟨(signs i j).2.mp, (signs i j).1.mp⟩⟩
  have adm : Admissible (graph B hb) := RelayChain.Obstructions.admissible_of_embedding sub ha
  exact permanent_of_noHybrid hb adm r eq
    (noHybrid_of_principal_no_marked B r (principal_of_admissible hb adm) (exclude B signs r eq))

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``chain_avoids_zero, ``mass_contains, ``Phase.hit, ``Phase.no_saturated_core,
      ``Phase.exclude_prefix, ``Phase.eventual_product, ``Phase.chain_contains,
      ``Phase.prefix_on_hull, ``available_over_prefix, ``chain_condition,
      ``permanent_of_noHybrid, ``qualitative_of_no_marked] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid
