import Maths.SixSpeciesClassification.Hybrid.ExtendedCohort
import Maths.SixSpeciesClassification.Hybrid.Point249Conclusion
import Maths.SixSpeciesClassification.Hybrid.Point288Conclusion
import Maths.SixSpeciesClassification.Hybrid.Point828Conclusion
import Maths.SixSpeciesClassification.Hybrid.Point846Conclusion
import Maths.SixSpeciesClassification.Hybrid.Point847Conclusion
import Maths.SixSpeciesClassification.Hybrid.Point871Conclusion
import Maths.SixSpeciesClassification.Hybrid.Point878Conclusion
import Maths.SixSpeciesClassification.Hybrid.Point879Conclusion
import Maths.SixSpeciesClassification.Hybrid.Point1783Conclusion
import Maths.SixSpeciesClassification.Hybrid.Point1798Conclusion
import Maths.SixSpeciesClassification.Hybrid.Point1799Conclusion

/-! Include the eleven applications requiring isolated-support exclusions. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.IsolatedCohort
open Maths.Counterexample CondensedFacetTransport
open Points (Key PermanentKey)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def additions : List Key :=
  [Point249Conclusion.key, Point288Conclusion.key, Point828Conclusion.key, Point846Conclusion.key, Point847Conclusion.key, Point871Conclusion.key, Point878Conclusion.key, Point879Conclusion.key, Point1783Conclusion.key, Point1798Conclusion.key, Point1799Conclusion.key]

def keys : List Key := ExtendedCohort.keys ++ additions

theorem fresh : additions.length = 11 ∧ additions.Nodup ∧
    ∀ k ∈ additions, k ∈ CertificateOrbits.keys ∧ k ∉ ExtendedCohort.keys := by
  decide +kernel

theorem checked : keys.length = 294 ∧ keys.Nodup ∧
    ∀ k ∈ keys, k ∈ CertificateOrbits.keys := by
  unfold keys
  refine ⟨?_, List.nodup_append.mpr ⟨ExtendedCohort.checked.2.1, fresh.2.1, ?_⟩, ?_⟩
  · rw [List.length_append, ExtendedCohort.checked.1, fresh.1]
  · intro a ha b hb eq
    subst a
    exact (fresh.2.2 b hb).2 ha
  · intro k hk
    rcases List.mem_append.mp hk with h | h
    · exact ExtendedCohort.checked.2.2 k h
    · exact (fresh.2.2 k h).1

theorem distinct_orbits :
    keys.length = 294 ∧ keys.Nodup ∧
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
  · exact ExtendedCohort.end_to_end A ⟨k,old,matching⟩
  simp only [additions, List.mem_cons, List.not_mem_nil, or_false] at additional
  rcases additional with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Point249Conclusion.end_to_end A matching
  · exact Point288Conclusion.end_to_end A matching
  · exact Point828Conclusion.end_to_end A matching
  · exact Point846Conclusion.end_to_end A matching
  · exact Point847Conclusion.end_to_end A matching
  · exact Point871Conclusion.end_to_end A matching
  · exact Point878Conclusion.end_to_end A matching
  · exact Point879Conclusion.end_to_end A matching
  · exact Point1783Conclusion.end_to_end A matching
  · exact Point1798Conclusion.end_to_end A matching
  · exact Point1799Conclusion.end_to_end A matching

theorem resolved : ∀ k ∈ additions.toFinset, PermanentKey k := by
  intro k hk B signs
  exact end_to_end B ⟨k,List.mem_append.mpr (.inr (List.mem_toFinset.mp hk)),Equiv.refl _,signs⟩

theorem subset_remainder : additions.toFinset ⊆ ExtendedCohort.rest := by
  intro k hk
  obtain ⟨inside, outside⟩ := fresh.2.2 k (List.mem_toFinset.mp hk)
  unfold ExtendedCohort.keys at outside
  refine Finset.mem_sdiff.mpr ⟨?_,fun h =>
    outside (List.mem_append.mpr (.inr (List.mem_toFinset.mp h)))⟩
  have before : k ∉ Progress060.keys := fun h => outside (List.mem_append.mpr (.inl h))
  unfold Progress060.keys at before
  refine Finset.mem_sdiff.mpr ⟨?_,fun h =>
    before (List.mem_append.mpr (.inr (List.mem_toFinset.mp h)))⟩
  have prev : k ∉ Progress030.keys := fun h => before (List.mem_append.mpr (.inl h))
  unfold Progress030.keys at prev
  refine Finset.mem_sdiff.mpr ⟨?_,fun h =>
    prev (List.mem_append.mpr (.inr (List.mem_toFinset.mp h)))⟩
  have old : k ∉ BatchProgress003.keys := fun h => prev (List.mem_append.mpr (.inl h))
  unfold BatchProgress003.keys at old
  refine Finset.mem_sdiff.mpr ⟨?_,fun h =>
    old (List.mem_append.mpr (.inr (List.mem_toFinset.mp h)))⟩
  exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr inside,fun h =>
    old (List.mem_append.mpr (.inl (List.mem_toFinset.mp h)))⟩

def rest : Finset Key := ExtendedCohort.rest \ additions.toFinset

theorem remaining_count : rest.card = 386 := by
  unfold rest
  rw [Finset.card_sdiff_of_subset subset_remainder, ExtendedCohort.remaining_count,
    List.toFinset_card_of_nodup fresh.2.1, fresh.1]

theorem remove_additions (ks : Finset Key) :
    (∀ k ∈ ks, PermanentKey k) ↔ ∀ k ∈ ks \ additions.toFinset, PermanentKey k := by
  constructor
  · exact fun h k hk => h k (Finset.mem_sdiff.mp hk).1
  · intro h k hk
    by_cases present : k ∈ additions.toFinset
    · exact resolved k present
    · exact h k (Finset.mem_sdiff.mpr ⟨hk,present⟩)

theorem cohort_iff :
    (∀ k ∈ ExtendedCohort.rest, PermanentKey k) ↔ ∀ k ∈ rest, PermanentKey k :=
  remove_additions ExtendedCohort.rest

open Lean Elab Command in
run_cmd do
  for decl in #[``fresh, ``checked, ``distinct_orbits, ``end_to_end, ``resolved, ``subset_remainder, ``remaining_count, ``remove_additions, ``cohort_iff] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.IsolatedCohort
