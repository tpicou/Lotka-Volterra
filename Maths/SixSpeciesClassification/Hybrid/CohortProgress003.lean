import Maths.SixSpeciesClassification.Hybrid.ResidualVerified
import Maths.SixSpeciesClassification.Hybrid.CohortBatch001
import Maths.SixSpeciesClassification.Hybrid.CohortBatch002
import Maths.SixSpeciesClassification.Hybrid.CohortBatch003

/-! Cumulative through batch 003. Each new key is in the literal 432-key remainder. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.CohortProgress003
open Maths.Counterexample CondensedFacetTransport
open Points (Key PermanentKey)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def keys : List Key :=
    CohortBatch001.keys ++
    (CohortBatch002.keys ++
    (CohortBatch003.keys))

theorem checked : keys.length = 20 ∧ keys.Nodup ∧
    ∀ k ∈ keys, k ∈ CertificateOrbits.keys ∧ k ∉ VerifiedCohort.keys := by
  decide +kernel

theorem subset_remainder : keys.toFinset ⊆ Points.cohortRemainder := by
  intro k hk
  obtain ⟨inside, fresh⟩ := checked.2.2 k (List.mem_toFinset.mp hk)
  exact Finset.mem_sdiff.mpr
    ⟨List.mem_toFinset.mpr inside, fun hv => fresh (List.mem_toFinset.mp hv)⟩

theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,matching⟩ := member
  rcases List.mem_append.mp hk with h | hk
  · exact CohortBatch001.end_to_end A ⟨k,h,matching⟩
  rcases List.mem_append.mp hk with h | hk
  · exact CohortBatch002.end_to_end A ⟨k,h,matching⟩
  exact CohortBatch003.end_to_end A ⟨k,hk,matching⟩

theorem resolved : ∀ k ∈ keys.toFinset, PermanentKey k := by
  intro k hk B signs
  exact end_to_end B ⟨k,List.mem_toFinset.mp hk,Equiv.refl _,signs⟩

def rest : Finset Key := Points.cohortRemainder \ keys.toFinset

theorem remaining_count : rest.card = 412 := by
  unfold rest
  rw [Finset.card_sdiff_of_subset subset_remainder, Points.cohort_remainder_count,
    List.toFinset_card_of_nodup checked.2.1, checked.1]

theorem cohort_iff :
    (∀ k ∈ Points.cohortRemainder, PermanentKey k) ↔ ∀ k ∈ rest, PermanentKey k := by
  constructor
  · exact fun h k hk => h k (Finset.mem_sdiff.mp hk).1
  · intro h k hk
    by_cases present : k ∈ keys.toFinset
    · exact resolved k present
    · exact h k (Finset.mem_sdiff.mpr ⟨hk,present⟩)

theorem required_iff_remaining :
    Points.Required ↔ (∀ k ∈ rest, PermanentKey k) ∧
      (∀ k ∈ Points.outsideCohort, PermanentKey k) := by
  rw [Points.required_iff_remainder_and_outside, cohort_iff]

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``checked, ``subset_remainder, ``end_to_end, ``resolved, ``remaining_count, ``cohort_iff, ``required_iff_remaining] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.CohortProgress003
