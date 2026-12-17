import Maths.SixSpeciesClassification.Hybrid.Singleton
import Maths.SixSpeciesClassification.Hybrid.Query

/-! Sufficiency for coupled 1+5 or 5+1 patterns via a strict hybrid
certificate on the padded restriction. Only the latter is submitted to
the arithmetic checker. -/
namespace Maths.SixSpeciesClassification.Hybrid.Singleton
open Maths.Counterexample
open RelayChain.Obstructions (Admissible Embeds)
open PositiveEquilibriumNormalization (interaction diagonal_minus_one interaction_signs)
noncomputable section

/-- This finite exclusion is stronger than merely knowing qualitative
permanence of the uncoupled restriction. -/
def Exclusion (A : Interaction) : Prop :=
  ∀ B : Interaction, Maths.LotkaVolterra.SameSigns B A →
    ∀ r : State, (∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0) →
      ¬ Witness (feasible B r) (rate B r)

theorem exclusion_of_frozen {A : Interaction} (k : Species)
    (hn : ∀ i, A i i < 0) (ha : Admissible (graph A hn)) (sep : Separated A k)
    (exclude : Exclusion (isolated A k)) : Exclusion A := by
  rintro B signs r ⟨q,hq,eq⟩ bad
  have hb i := (signs i i).1.mpr (hn i)
  have sub : Embeds (graph B hb) (graph A hn) :=
    ⟨Function.Embedding.refl _, fun i j _ => ⟨(signs i j).2.mp, (signs i j).1.mp⟩⟩
  have adm : Admissible (graph B hb) := RelayChain.Obstructions.admissible_of_embedding sub ha
  exact exclude (isolated B k) (isolated_same k signs) _ ⟨q,hq,intrinsic_eq (isolated B k) q⟩
    (witness_of_coupled B r q k hb adm (separated_same signs sep) hq eq bad)

theorem exclusion_of_query {A : Interaction}
    (hn : ∀ i, A i i < 0) (ha : Admissible (graph A hn)) (relax : Values → Prop)
    (represent : ∀ C : Interaction, Maths.LotkaVolterra.SameSigns C A →
      (∀ i, C i i = -1) → relax (unitValues C))
    (refute : ∀ a, relax a → ¬ Query a) : Exclusion A := by
  rintro B signs r ⟨q,hq,eq⟩ bad
  have hb i := (signs i i).1.mpr (hn i)
  have sub : Embeds (graph B hb) (graph A hn) :=
    ⟨Function.Embedding.refl _, fun i j _ => ⟨(signs i j).2.mp, (signs i j).1.mp⟩⟩
  have adm : Admissible (graph B hb) := RelayChain.Obstructions.admissible_of_embedding sub ha
  let C := interaction B q
  have same : Maths.LotkaVolterra.SameSigns C A := by
    intro i j
    obtain ⟨neg,pos,_⟩ := interaction_signs B q hb hq i j
    exact ⟨neg.trans (signs i j).1,pos.trans (signs i j).2⟩
  apply refute _ (represent C same (diagonal_minus_one B q hb hq))
  refine query_of_marked B r (principal_of_admissible hb adm) (unitValues C) ?_ bad
  intro S i hi
  rw [← unitValues_eq C S i hi]
  exact normalized_sign B r q hb adm hq eq S i hi

/-- A single refutation for a padded five-species class handles every
admissible choice of coupling to one extra source or sink. -/
theorem qualitative_of_frozen_query {A : Interaction} (k : Species)
    (hn : ∀ i, A i i < 0) (ha : Admissible (graph A hn)) (sep : Separated A k)
    (relax : Values → Prop)
    (represent : ∀ C : Interaction, Maths.LotkaVolterra.SameSigns C (isolated A k) →
      (∀ i, C i i = -1) → relax (unitValues C))
    (refute : ∀ a, relax a → ¬ Query a) :
    Maths.LotkaVolterra.QualitativelyPermanent A :=
  qualitative_of_no_marked hn ha (exclusion_of_frozen k hn ha sep
    (exclusion_of_query (isolated_neg k hn) (isolated_admissible k hn ha)
      relax represent refute))

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``exclusion_of_frozen, ``exclusion_of_query, ``qualitative_of_frozen_query] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Singleton
