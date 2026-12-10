import Maths.Counterexample.Permanence
import Maths.SixSpeciesClassification.Classification
import Maths.SixSpeciesClassification.AveragedFamilyPermanence
import Maths.SixSpeciesClassification.DistinctPermanence
import Maths.SixSpeciesClassification.OrderedLossPermanence
import Maths.SixSpeciesClassification.ProfileAUVWPermanence

namespace Maths.SixSpeciesClassification
open Maths.Counterexample ProfileACanonical

/-- Unconditional correspondence. No cycle, equilibrium or existence
hypothesis is needed to identify the two formal statements. -/
theorem ecological_iff_common (A : Interaction) :
    EcologicalPermanence A ↔ Maths.LotkaVolterra.QualitativelyPermanent A := by
  constructor
  · intro h B signs r eq
    exact ⟨h.2 B signs r eq, (permanent_iff_eventual_box B r).mp (h.1 B signs r eq)⟩
  · intro h
    exact ⟨qualitative_of_common h, fun B signs r eq => (h B signs r eq).1⟩

private theorem transfer_sign {p : Fin 6 → Fin 6 → ArcSign} {A B : Interaction}
    (h : ∀ i j, RealizesSign (p i j) (A i j)) (signs : Maths.LotkaVolterra.SameSigns B A) :
    ∀ i j, RealizesSign (p i j) (B i j) := by
  intro i j
  refine ⟨fun h0 => ?_, fun h1 => (signs i j).2.mpr ((h i j).2.1 h1),
    fun h2 => (signs i j).1.mpr ((h i j).2.2 h2)⟩
  have zero := (h i j).1 h0
  have transfer := signs i j
  rw [zero] at transfer
  exact le_antisymm (le_of_not_gt (fun hb => (lt_irrefl _) (transfer.2.mp hb)))
    (le_of_not_gt (fun hb => (lt_irrefl _) (transfer.1.mp hb)))

private theorem common_of_endpoint {p : Fin 6 → Fin 6 → ArcSign} {A : Interaction}
    (hA : ∀ i j, RealizesSign (p i j) (A i j))
    (endpoint : ∀ B : Interaction, (∀ i j, RealizesSign (p i j) (B i j)) →
      ∀ r q : State, (∀ i, 0 < q i) → (∀ i, perCapita B r q i = 0) →
      Permanent B r ∧ ∀ z : State, (∀ i, 0 < z i) →
        ∃ x : ℝ → State, x 0 = z ∧ Solution B r x ∧ (∀ t ≥ 0, ∀ i, 0 < x t i) ∧
        ∀ y : ℝ → State, y 0 = z → Solution B r y → ∀ t ≥ 0, y t = x t) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  rintro B signs r ⟨q,hq,eq⟩
  obtain ⟨bounds, exists_sol⟩ := endpoint B (transfer_sign hA signs) r q hq eq
  refine ⟨fun z hz => ?_, (permanent_iff_eventual_box B r).mp bounds⟩
  obtain ⟨x,x0,sol,pos,_⟩ := exists_sol z hz
  exact ⟨x,x0,sol,pos⟩

theorem profile_a_common (u v w : Bool) {A : Interaction}
    (hA : ∀ i j, RealizesSign (ProfileAFamily.canonical u v w i j) (A i j)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  apply common_of_endpoint hA
  intro B hB r q hq eq
  cases h : ProfileAFamily.relative u v w with
  | none =>
    exact ProfileAPermanence.profile_a_end_to_end B r q
      (by intro i j; simpa only [ProfileAFamily.canonical,h] using hB i j) hq eq
  | some k =>
    have realized : ProfileAUVWRealization.Realizes k B := by
      intro i j
      simpa only [ProfileAFamily.canonical,h] using hB i j
    exact ⟨ProfileAUVWPermanence.permanent realized r q hq eq,
      ProfileAUVWRealization.global_solution realized r⟩

theorem distinct_common (o : Fin 16) {A : Interaction}
    (hA : ∀ i j, RealizesSign (DistinctCensus.canonicalPattern o i j) (A i j)) :
    Maths.LotkaVolterra.QualitativelyPermanent A :=
  common_of_endpoint hA (DistinctPermanence.canonical_end_to_end o)

theorem averaged_common (o : Fin 8) {A : Interaction}
    (hA : ∀ i j, RealizesSign (AveragedFamilyPermanence.canonicalPattern o i j) (A i j)) :
    Maths.LotkaVolterra.QualitativelyPermanent A :=
  common_of_endpoint hA (AveragedFamilyPermanence.canonical_end_to_end o)

theorem ordered_loss_common (o : Fin 4) {A : Interaction}
    (hA : ∀ i j, RealizesSign (OrderedLossFamily.canonicalPattern o i j) (A i j)) :
    Maths.LotkaVolterra.QualitativelyPermanent A :=
  common_of_endpoint hA (OrderedLossPermanence.canonical_end_to_end o)

end Maths.SixSpeciesClassification
