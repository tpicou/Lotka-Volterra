import Maths.SixSpeciesClassification.Hybrid.CohortProgress001
import Maths.SixSpeciesClassification.Hybrid.PositiveFrontier

/-! Combine the previously verified classes with the new signed keys. Only
the final two implications need the remaining classification hypotheses. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.CohortFrontier001
open Maths.Counterexample CondensedFacetTransport
open Points (Key PermanentKey)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def keys : List Key := VerifiedCohort.keys ++ CohortProgress001.keys

theorem checked : keys.length = 261 ∧ keys.Nodup ∧
    ∀ k ∈ keys, k ∈ CertificateOrbits.keys := by
  unfold keys
  refine ⟨?_, List.nodup_append.mpr ⟨VerifiedCohort.checked.2.1, CohortProgress001.checked.2.1, ?_⟩, ?_⟩
  · rw [List.length_append, VerifiedCohort.checked.1, CohortProgress001.checked.1]
  · intro a ha b hb eq
    subst a
    exact (CohortProgress001.checked.2.2 b hb).2 ha
  · intro k hk
    rcases List.mem_append.mp hk with h | h
    · exact VerifiedCohort.checked.2.2 k h
    · exact (CohortProgress001.checked.2.2 k h).1

theorem distinct_orbits :
    keys.length = 261 ∧ keys.Nodup ∧
    (∀ k ∈ keys, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    ∀ (B : Interaction) (k : Key), k ∈ keys → ∀ l ∈ keys,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l := by
  refine ⟨checked.1,checked.2.1,fun k _ => CertificateOrbits.representative k,?_⟩
  intro B k hk l hl
  exact CertificateOrbits.orbit_unique B k (checked.2.2 k hk) l (checked.2.2 l hl)

theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,matching⟩ := member
  rcases List.mem_append.mp hk with old | fresh
  · exact VerifiedCohort.end_to_end A ⟨k,old,matching⟩
  · exact CohortProgress001.end_to_end A ⟨k,fresh,matching⟩

theorem cohort_subset : Points.cohortRemainder ⊆ Extra.frontier := by
  intro k hk
  refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
  · rw [Extra.partition_remaining.1, Extra.forest_partition.1]
    exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inl hk)))
  · intro inAdaptive
    apply Finset.disjoint_left.mp Extra.forest_partition.2 hk
    rw [Extra.outside_packet_partition]
    exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inl inAdaptive)))

def pending : Finset Key := Extra.frontier \ CohortProgress001.keys.toFinset

theorem pending_count : pending.card = 1436 := by
  have sub : CohortProgress001.keys.toFinset ⊆ Extra.frontier :=
    fun _ h => cohort_subset (CohortProgress001.subset_remainder h)
  unfold pending
  rw [Finset.card_sdiff_of_subset sub, Extra.frontier_count,
    List.toFinset_card_of_nodup CohortProgress001.checked.2.1, CohortProgress001.checked.1]

theorem required_iff_pending :
    Points.Required ↔ ∀ k ∈ pending, PermanentKey k := by
  rw [Extra.required_iff_frontier]
  constructor
  · exact fun h k hk => h k (Finset.mem_sdiff.mp hk).1
  · intro h k hk
    by_cases present : k ∈ CohortProgress001.keys.toFinset
    · exact CohortProgress001.resolved k present
    · exact h k (Finset.mem_sdiff.mpr ⟨hk,present⟩)

theorem criterion_of_pending
    (five : Assembly.Checked remainingFive)
    (other : Assembly.Checked Assembly.otherIndices)
    (points : ∀ k ∈ pending, PermanentKey k) :
    CriterionSuffices :=
  criterion_of_frontier five other (Extra.required_iff_frontier.mp (required_iff_pending.mpr points))

theorem criterion_of_groups
    (five : Assembly.Checked remainingFive)
    (other : Assembly.Checked Assembly.otherIndices)
    (additional : Extra.Resolves Extra.splitRows)
    (cohort : ∀ k ∈ CohortProgress001.rest, PermanentKey k)
    (panel : WallPanel.Required)
    (portfolio : WallInput.Required (Portfolio2028.arcs,Portfolio2028.negatives))
    (remaining : Extra.Resolves Portfolio2028.remaining) :
    CriterionSuffices :=
  criterion_of_frontier_groups five other additional
    (CohortProgress001.cohort_iff.mpr cohort) panel portfolio remaining

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``checked, ``distinct_orbits, ``end_to_end, ``cohort_subset, ``pending_count, ``required_iff_pending, ``criterion_of_pending, ``criterion_of_groups] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.CohortFrontier001
