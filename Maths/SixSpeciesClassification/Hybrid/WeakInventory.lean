import Maths.SixSpeciesClassification.Hybrid.WeakAssignments
import Maths.SixSpeciesClassification.Hybrid.Weak01
import Maths.SixSpeciesClassification.Hybrid.Weak02
import Maths.SixSpeciesClassification.Hybrid.Weak03
import Maths.SixSpeciesClassification.Hybrid.Weak04
import Maths.SixSpeciesClassification.Hybrid.Weak05
import Maths.SixSpeciesClassification.Hybrid.Weak06

/-! The seven weak-cycle proofs cover the 505 assigned signed keys. -/
namespace Maths.SixSpeciesClassification.Hybrid.WeakInventory
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem permanent_of_rows {rows : List OptionalPilot.Row} {A N : Nat}
    (verified : rows.all (checked A N) = true)
    (cycles : GraphDecision.cycleAccepts (signed A N) = true)
    (bad : Optional.Refuted A N) (B : Interaction)
    (member : ∃ k ∈ rows.map OptionalPilot.Row.key, ∃ σ, Realizes k.1 k.2 (relabel σ B)) :
    Maths.LotkaVolterra.QualitativelyPermanent B := by
  obtain ⟨k,hk,σ,matchB⟩ := member
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hk
  have ok := List.all_eq_true.mp verified w hw
  unfold checked at ok
  exact Optional.permanent_of_assigned_relabel ok cycles bad B σ matchB

theorem additional_end_to_end (B : Interaction)
    (member : ∃ k ∈ additionalKeys, ∃ σ, Realizes k.1 k.2 (relabel σ B)) :
    Maths.LotkaVolterra.QualitativelyPermanent B := by
  obtain ⟨k,hk,signs⟩ := member
  simp only [additionalKeys, List.mem_append] at hk
  rcases hk with h1 | h2 | h3 | h4 | h5 | h6
  · exact permanent_of_rows checked01 Weak01.cycles Weak01.weak_refuted B ⟨k,h1,signs⟩
  · exact permanent_of_rows checked02 Weak02.cycles Weak02.weak_refuted B ⟨k,h2,signs⟩
  · exact permanent_of_rows checked03 Weak03.cycles Weak03.weak_refuted B ⟨k,h3,signs⟩
  · exact permanent_of_rows checked04 Weak04.cycles Weak04.weak_refuted B ⟨k,h4,signs⟩
  · exact permanent_of_rows checked05 Weak05.cycles Weak05.weak_refuted B ⟨k,h5,signs⟩
  · exact permanent_of_rows checked06 Weak06.cycles Weak06.weak_refuted B ⟨k,h6,signs⟩

/-- Includes each of the original 199 keys once. Any permutation of the
species is allowed in addition to the assignment stored in the table. -/
theorem end_to_end (B : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ B)) :
    Maths.LotkaVolterra.QualitativelyPermanent B := by
  obtain ⟨k,hk,signs⟩ := member
  unfold keys at hk
  rcases List.mem_append.mp hk with old | more
  · exact OptionalExtended.permanent_for_assigned_keys B ⟨k,old,signs⟩
  · exact additional_end_to_end B ⟨k,more,signs⟩

theorem canonical_end_to_end (k : Nat × Nat) (hk : k ∈ keys)
    (B : Interaction) (signs : Realizes k.1 k.2 B) :
    Maths.LotkaVolterra.QualitativelyPermanent B :=
  end_to_end B ⟨k,hk,Equiv.refl _,signs⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``permanent_of_rows, ``additional_end_to_end, ``end_to_end,
      ``canonical_end_to_end] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.WeakInventory
