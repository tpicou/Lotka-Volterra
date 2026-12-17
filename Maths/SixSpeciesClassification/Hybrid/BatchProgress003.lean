import Maths.SixSpeciesClassification.Hybrid.BatchProgress002
import Maths.SixSpeciesClassification.Hybrid.CohortFrontier003
import Maths.SixSpeciesClassification.Hybrid.Point610Conclusion
import Maths.SixSpeciesClassification.Hybrid.Point227Conclusion
import Maths.SixSpeciesClassification.Hybrid.OuterCriterion
import Maths.SixSpeciesClassification.Hybrid.Template82
import Maths.SixSpeciesClassification.Hybrid.Template86
import Maths.SixSpeciesClassification.Hybrid.Template64

/-! The two moment arguments and the first twenty paired rows extend the
original cohort by 22 distinct orbits. The two final implications retain
the outstanding premises for the general positive direction. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.BatchProgress003
open Maths.Counterexample CondensedFacetTransport
open Points (Key PermanentKey)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def additions : List Key :=
  Point227Conclusion.key :: Point610Conclusion.key :: CohortProgress003.keys

def keys : List Key := VerifiedCohort.keys ++ additions

theorem fresh : additions.length = 22 ∧ additions.Nodup ∧
    ∀ k ∈ additions, k ∈ CertificateOrbits.keys ∧ k ∉ VerifiedCohort.keys := by
  decide +kernel

theorem checked : keys.length = 270 ∧ keys.Nodup ∧
    ∀ k ∈ keys, k ∈ CertificateOrbits.keys := by
  unfold keys
  refine ⟨?_, List.nodup_append.mpr ⟨VerifiedCohort.checked.2.1, fresh.2.1, ?_⟩, ?_⟩
  · rw [List.length_append, VerifiedCohort.checked.1, fresh.1]
  · intro a ha b hb eq
    subst a
    exact (fresh.2.2 b hb).2 ha
  · intro k hk
    rcases List.mem_append.mp hk with h | h
    · exact VerifiedCohort.checked.2.2 k h
    · exact (fresh.2.2 k h).1

theorem distinct_orbits :
    keys.length = 270 ∧ keys.Nodup ∧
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
  rcases List.mem_append.mp hk with old | additional
  · exact VerifiedCohort.end_to_end A ⟨k,old,matching⟩
  rcases List.mem_cons.mp additional with rfl | tail
  · exact Point227Conclusion.end_to_end A matching
  rcases List.mem_cons.mp tail with rfl | rest
  · exact Point610Conclusion.end_to_end A matching
  exact CohortProgress003.end_to_end A ⟨k,rest,matching⟩

theorem resolved : ∀ k ∈ additions.toFinset, PermanentKey k := by
  intro k hk B signs
  exact end_to_end B ⟨k,List.mem_append.mpr (.inr (List.mem_toFinset.mp hk)),Equiv.refl _,signs⟩

theorem subset_remainder : additions.toFinset ⊆ Points.cohortRemainder := by
  intro k hk
  obtain ⟨inside, outside⟩ := fresh.2.2 k (List.mem_toFinset.mp hk)
  exact Finset.mem_sdiff.mpr
    ⟨List.mem_toFinset.mpr inside, fun hv => outside (List.mem_toFinset.mp hv)⟩

def rest : Finset Key := Points.cohortRemainder \ additions.toFinset

theorem remaining_count : rest.card = 410 := by
  unfold rest
  rw [Finset.card_sdiff_of_subset subset_remainder, Points.cohort_remainder_count,
    List.toFinset_card_of_nodup fresh.2.1, fresh.1]

theorem cohort_iff :
    (∀ k ∈ Points.cohortRemainder, PermanentKey k) ↔ ∀ k ∈ rest, PermanentKey k := by
  constructor
  · exact fun h k hk => h k (Finset.mem_sdiff.mp hk).1
  · intro h k hk
    by_cases present : k ∈ additions.toFinset
    · exact resolved k present
    · exact h k (Finset.mem_sdiff.mpr ⟨hk,present⟩)

theorem fresh_subset : additions.toFinset ⊆ Extra.pending := by
  intro k hk
  have hc := subset_remainder hk
  exact Finset.mem_sdiff.mpr ⟨CohortFrontier003.cohort_subset hc,
    fun h => Finset.disjoint_left.mp Extra.split_disjoint_cohort (Extra.applied_subset h) hc⟩

def pending : Finset Key := Extra.pending \ additions.toFinset

theorem pending_count : pending.card = 1319 := by
  unfold pending
  rw [Finset.card_sdiff_of_subset fresh_subset, Extra.counts.2,
    List.toFinset_card_of_nodup fresh.2.1, fresh.1]

theorem required_iff_pending :
    Points.Required ↔ ∀ k ∈ pending, PermanentKey k := by
  rw [Extra.required_iff_pending]
  constructor
  · exact fun h k hk => h k (Finset.mem_sdiff.mp hk).1
  · intro h k hk
    by_cases present : k ∈ additions.toFinset
    · exact resolved k present
    · exact h k (Finset.mem_sdiff.mpr ⟨hk,present⟩)

def fiveLeft := BatchProgress002.fiveLeft.tail.tail.tail

theorem five_count : fiveLeft.length = 30 := by decide +kernel

theorem extend_five (checks : Assembly.Checked fiveLeft) :
    Assembly.Checked remainingFive :=
  BatchProgress002.extend_five
    (Assembly.add (j := 57) Template82.cycles Template82.weak_refuted (by decide +kernel)
      (Assembly.add (j := 66) Template86.cycles Template86.weak_refuted (by decide +kernel)
        (Assembly.add (j := 72) Template64.cycles Template64.weak_refuted (by decide +kernel) checks)))

theorem criterion_of_pending
    (five : Assembly.Checked fiveLeft)
    (other : Assembly.Checked Assembly.otherIndices)
    (points : ∀ k ∈ pending, PermanentKey k) :
    CriterionSuffices :=
  criterion_of_frontier (extend_five five) other
    (Extra.required_iff_frontier.mp (required_iff_pending.mpr points))

theorem criterion_of_groups
    (five : Assembly.Checked fiveLeft)
    (other : Assembly.Checked Assembly.otherIndices)
    (additional : ∀ k ∈ Extra.extraLeft, PermanentKey k)
    (cohort : ∀ k ∈ rest, PermanentKey k)
    (panel : WallPanel.Required)
    (portfolio : WallInput.Required (Portfolio2028.arcs,Portfolio2028.negatives))
    (outer : Outer66.Required)
    (remaining : Extra.Resolves Outer66.remaining) :
    CriterionSuffices :=
  Extra.criterion_of_progress (extend_five five) other additional
    (cohort_iff.mpr cohort) panel portfolio
    ((Outer66.remaining_iff outer).mpr remaining)

open Lean Elab Command in
run_cmd do
  for decl in #[``fresh,``checked,``distinct_orbits,``end_to_end,``resolved,``subset_remainder,
      ``remaining_count,``cohort_iff,``fresh_subset,``pending_count,``required_iff_pending,``five_count,
      ``extend_five,``criterion_of_pending,``criterion_of_groups] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.BatchProgress003
