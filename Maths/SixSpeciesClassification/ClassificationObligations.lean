import Maths.SixSpeciesClassification.PermanenceEquivalence

/-! A decomposition of the locked target. HKS Theorem 2.3 (J. Math.
Biol. 57, 2008, 863–881) is represented by an explicit proof argument. -/
namespace Maths.SixSpeciesClassification
open Maths.Counterexample
open RelayChain.Obstructions (Admissible Embeds)

def HKSCycleNecessity : Prop :=
  ∀ (A : Interaction) (hn : ∀ i, A i i < 0),
    Maths.LotkaVolterra.QualitativelyPermanent A → Admissible (graph A hn)

def ObstructionHostFailure : Prop :=
  ∀ (A : Interaction) (hn : ∀ i, A i i < 0), Admissible (graph A hn) →
    ∀ s ∈ catalogue, Embeds s.graph (graph A hn) → ¬ Maths.LotkaVolterra.QualitativelyPermanent A

def CriterionSuffices : Prop :=
  ∀ (A : Interaction) (hn : ∀ i, A i i < 0),
    Criterion (graph A hn) → Maths.LotkaVolterra.QualitativelyPermanent A

/-- Both directions, with the outstanding hypotheses visible in the type.
This theorem introduces no project axioms. -/
theorem classification_of_obligations (hks : HKSCycleNecessity)
    (hosts : ObstructionHostFailure) (positive : CriterionSuffices) : Classification := by
  intro A hn
  rw [ecological_iff_common]
  refine ⟨fun hp => ⟨hks A hn hp, fun s hs emb => hosts A hn (hks A hn hp) s hs emb hp⟩, positive A hn⟩

end Maths.SixSpeciesClassification
