import Maths.SixSpeciesClassification.Hybrid.IsolatedCohort
import Maths.SixSpeciesClassification.Hybrid.Point523Conclusion
import Maths.SixSpeciesClassification.Hybrid.Point525Conclusion
import Maths.SixSpeciesClassification.Hybrid.Point1540Conclusion
import Maths.SixSpeciesClassification.Hybrid.Point1542Conclusion

/-! Include the four applications with the additional C to B coefficient. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.CBCohort
open Maths.Counterexample CondensedFacetTransport
open Points (Key PermanentKey)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def additions : List Key :=
  [Point523Conclusion.key, Point525Conclusion.key, Point1540Conclusion.key, Point1542Conclusion.key]

def keys : List Key := IsolatedCohort.keys ++ additions

theorem fresh : additions.length = 4 ∧ additions.Nodup ∧
    ∀ k ∈ additions, k ∈ CertificateOrbits.keys ∧ k ∉ IsolatedCohort.keys := by
  decide +kernel

theorem checked : keys.length = 298 ∧ keys.Nodup ∧
    ∀ k ∈ keys, k ∈ CertificateOrbits.keys := by
  unfold keys
  refine ⟨?_, List.nodup_append.mpr ⟨IsolatedCohort.checked.2.1, fresh.2.1, ?_⟩, ?_⟩
  · rw [List.length_append, IsolatedCohort.checked.1, fresh.1]
  · intro a ha b hb eq
    subst a
    exact (fresh.2.2 b hb).2 ha
  · intro k hk
    rcases List.mem_append.mp hk with h | h
    · exact IsolatedCohort.checked.2.2 k h
    · exact (fresh.2.2 k h).1

theorem distinct_orbits :
    keys.length = 298 ∧ keys.Nodup ∧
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
  · exact IsolatedCohort.end_to_end A ⟨k,old,matching⟩
  simp only [additions, List.mem_cons, List.not_mem_nil, or_false] at additional
  rcases additional with rfl | rfl | rfl | rfl
  · exact Point523Conclusion.end_to_end A matching
  · exact Point525Conclusion.end_to_end A matching
  · exact Point1540Conclusion.end_to_end A matching
  · exact Point1542Conclusion.end_to_end A matching

theorem resolved : ∀ k ∈ additions.toFinset, PermanentKey k := by
  intro k hk B signs
  exact end_to_end B ⟨k,List.mem_append.mpr (.inr (List.mem_toFinset.mp hk)),Equiv.refl _,signs⟩

theorem subset_remainder : additions.toFinset ⊆ IsolatedCohort.rest := by
  intro k hk
  obtain ⟨inside, outside⟩ := fresh.2.2 k (List.mem_toFinset.mp hk)
  unfold IsolatedCohort.keys at outside
  refine Finset.mem_sdiff.mpr ⟨?_,fun h =>
    outside (List.mem_append.mpr (.inr (List.mem_toFinset.mp h)))⟩
  have prior : k ∉ ExtendedCohort.keys := fun h => outside (List.mem_append.mpr (.inl h))
  unfold ExtendedCohort.keys at prior
  refine Finset.mem_sdiff.mpr ⟨?_,fun h =>
    prior (List.mem_append.mpr (.inr (List.mem_toFinset.mp h)))⟩
  have before : k ∉ Progress060.keys := fun h => prior (List.mem_append.mpr (.inl h))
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

def rest : Finset Key := IsolatedCohort.rest \ additions.toFinset

theorem remaining_count : rest.card = 382 := by
  unfold rest
  rw [Finset.card_sdiff_of_subset subset_remainder, IsolatedCohort.remaining_count,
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
    (∀ k ∈ IsolatedCohort.rest, PermanentKey k) ↔ ∀ k ∈ rest, PermanentKey k :=
  remove_additions IsolatedCohort.rest

open Lean Elab Command in
run_cmd do
  for decl in #[``fresh, ``checked, ``distinct_orbits, ``end_to_end, ``resolved, ``subset_remainder, ``remaining_count, ``remove_additions, ``cohort_iff] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.CBCohort
