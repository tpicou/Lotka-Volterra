import Maths.SixSpeciesClassification.Hybrid.ResidualKeys
import Maths.SixSpeciesClassification.CertificateOrbits

/-! Inclusion of the original 680 signed keys in the residual point table.
This finite check does not require a permanence assumption about the cohort. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Points

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def cohortKeys : Finset Key := CertificateOrbits.keys.toFinset
def outsideCohort : Finset Key := residualKeys \ cohortKeys

private def stripe (k : Key) : Fin 37 := Fin.ofNat 37 (k.1 + 7*k.2)

private def sliceKeys (xs : List Key) (i : Fin 37) :=
  xs.filter fun k => stripe k == i

private theorem in_slice {k : Key} {xs : List Key} (hk : k ∈ xs) :
    k ∈ sliceKeys xs (stripe k) :=
  List.mem_filter.mpr ⟨hk, beq_self_eq_true _⟩

/-- Only the comparisons are partitioned. Both masks are compared exactly. -/
private theorem checked_slice (i : Fin 37) :
    ∀ k ∈ sliceKeys CertificateOrbits.keys i,
      k ∈ sliceKeys keys.toList i ∧ k ∉ sliceKeys WeakInventory.keys i := by
  fin_cases i <;> (as_aux_lemma => decide +kernel)

theorem cohort_subset_residual : cohortKeys ⊆ residualKeys := by
  intro k hk
  have h : k ∈ CertificateOrbits.keys := List.mem_toFinset.mp hk
  obtain ⟨hp,hw⟩ := checked_slice (stripe k) k (in_slice h)
  unfold sliceKeys at hp
  exact mem_residual.mpr ⟨(List.mem_filter.mp hp).1, fun w => hw (in_slice w)⟩

theorem cohort_count : cohortKeys.card = 680 :=
  (List.toFinset_card_of_nodup
    (CertificateOrbits.distinct.of_map CertificateOrbits.keyScore)).trans
    CertificateOrbits.table_checked.1

theorem outside_cohort_count : outsideCohort.card = 1045 := by
  unfold outsideCohort
  rw [Finset.card_sdiff_of_subset cohort_subset_residual, residual_count, cohort_count]

theorem mem_outside_cohort {k : Key} :
    k ∈ outsideCohort ↔ k ∈ residualKeys ∧ k ∉ CertificateOrbits.keys := by
  simp only [outsideCohort, cohortKeys, Finset.mem_sdiff, List.mem_toFinset]

theorem required_iff_cohort_and_outside :
    Required ↔ (∀ k ∈ cohortKeys, PermanentKey k) ∧
      (∀ k ∈ outsideCohort, PermanentKey k) := by
  rw [required_iff_residual]
  constructor
  · intro h
    exact ⟨fun k hk => h k (cohort_subset_residual hk),
      fun k hk => h k (mem_outside_cohort.mp hk).1⟩
  · rintro ⟨inside, outside⟩ k hk
    by_cases h : k ∈ cohortKeys
    · exact inside k h
    · exact outside k (Finset.mem_sdiff.mpr ⟨hk,h⟩)

open Lean Elab Command in
run_cmd do
  for decl in #[``cohort_subset_residual, ``cohort_count, ``outside_cohort_count,
      ``mem_outside_cohort, ``required_iff_cohort_and_outside] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Points
