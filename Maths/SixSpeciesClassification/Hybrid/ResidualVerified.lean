import Maths.SixSpeciesClassification.Hybrid.ResidualCohort
import Maths.SixSpeciesClassification.VerifiedCohort

/-! Apply the existing 248-key theorem to the exact point obligations.
The remaining counts are relative to this theorem and the seven weak
templates. Later proofs may apply to some of the remaining keys. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Points

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def verifiedKeys : Finset Key := VerifiedCohort.keys.toFinset
def cohortRemainder : Finset Key := cohortKeys \ verifiedKeys
def afterVerified : Finset Key := residualKeys \ verifiedKeys

theorem verified_subset_cohort : verifiedKeys ⊆ cohortKeys := by
  intro k hk
  exact List.mem_toFinset.mpr (VerifiedCohort.checked.2.2 k (List.mem_toFinset.mp hk))

theorem verified_subset_residual : verifiedKeys ⊆ residualKeys := by
  intro k hk
  exact cohort_subset_residual (verified_subset_cohort hk)

theorem verified_count : verifiedKeys.card = 248 :=
  (List.toFinset_card_of_nodup VerifiedCohort.checked.2.1).trans VerifiedCohort.checked.1

theorem cohort_remainder_count : cohortRemainder.card = 432 := by
  unfold cohortRemainder
  rw [Finset.card_sdiff_of_subset verified_subset_cohort, cohort_count, verified_count]

theorem after_verified_count : afterVerified.card = 1477 := by
  unfold afterVerified
  rw [Finset.card_sdiff_of_subset verified_subset_residual, residual_count, verified_count]

theorem permanent_of_verified {k : Key} (hk : k ∈ verifiedKeys) : PermanentKey k := by
  intro B signs
  exact VerifiedCohort.end_to_end B ⟨k,List.mem_toFinset.mp hk,Equiv.refl _,signs⟩

theorem required_iff_after_verified :
    Required ↔ ∀ k ∈ afterVerified, PermanentKey k := by
  rw [required_iff_residual]
  constructor
  · exact fun h k hk => h k (Finset.mem_sdiff.mp hk).1
  · intro rest k hk
    by_cases h : k ∈ verifiedKeys
    · exact permanent_of_verified h
    · exact rest k (Finset.mem_sdiff.mpr ⟨hk,h⟩)

theorem required_iff_remainder_and_outside :
    Required ↔ (∀ k ∈ cohortRemainder, PermanentKey k) ∧
      (∀ k ∈ outsideCohort, PermanentKey k) := by
  rw [required_iff_cohort_and_outside]
  constructor
  · rintro ⟨inside, outside⟩
    exact ⟨fun k hk => inside k (Finset.mem_sdiff.mp hk).1, outside⟩
  · rintro ⟨rest, outside⟩
    refine ⟨?_, outside⟩
    intro k hk
    by_cases h : k ∈ verifiedKeys
    · exact permanent_of_verified h
    · exact rest k (Finset.mem_sdiff.mpr ⟨hk,h⟩)

open Lean Elab Command in
run_cmd do
  for decl in #[``verified_subset_cohort, ``verified_subset_residual, ``verified_count,
      ``cohort_remainder_count, ``after_verified_count, ``permanent_of_verified,
      ``required_iff_after_verified, ``required_iff_remainder_and_outside] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Points
