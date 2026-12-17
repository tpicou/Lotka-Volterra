import Maths.SixSpeciesClassification.Hybrid.Progress060
import Maths.SixSpeciesClassification.Hybrid.Point247Conclusion
import Maths.SixSpeciesClassification.Hybrid.Point287Conclusion
import Maths.SixSpeciesClassification.Hybrid.Point432Conclusion
import Maths.SixSpeciesClassification.Hybrid.Point826Conclusion
import Maths.SixSpeciesClassification.Hybrid.Point901Conclusion
import Maths.SixSpeciesClassification.Hybrid.Point1810Conclusion
import Maths.SixSpeciesClassification.Hybrid.Point433Conclusion
import Maths.SixSpeciesClassification.Hybrid.Point888Conclusion

/-! Eight further applications of the full permanence definition. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.ExtendedCohort
open Maths.Counterexample CondensedFacetTransport
open Points (Key PermanentKey)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def additions : List Key :=
  [Point247Conclusion.key, Point287Conclusion.key, Point432Conclusion.key, Point826Conclusion.key, Point901Conclusion.key, Point1810Conclusion.key, Point433Conclusion.key, Point888Conclusion.key]

def keys : List Key := Progress060.keys ++ additions

theorem fresh : additions.length = 8 ∧ additions.Nodup ∧
    ∀ k ∈ additions, k ∈ CertificateOrbits.keys ∧ k ∉ Progress060.keys := by
  decide +kernel

theorem checked : keys.length = 283 ∧ keys.Nodup ∧
    ∀ k ∈ keys, k ∈ CertificateOrbits.keys := by
  unfold keys
  refine ⟨?_, List.nodup_append.mpr ⟨Progress060.checked.2.1, fresh.2.1, ?_⟩, ?_⟩
  · rw [List.length_append, Progress060.checked.1, fresh.1]
  · intro a ha b hb eq
    subst a
    exact (fresh.2.2 b hb).2 ha
  · intro k hk
    rcases List.mem_append.mp hk with h | h
    · exact Progress060.checked.2.2 k h
    · exact (fresh.2.2 k h).1

theorem distinct_orbits :
    keys.length = 283 ∧ keys.Nodup ∧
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
  · exact Progress060.end_to_end A ⟨k,old,matching⟩
  simp only [additions, List.mem_cons, List.not_mem_nil, or_false] at additional
  rcases additional with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Point247Conclusion.end_to_end A matching
  · exact Point287Conclusion.end_to_end A matching
  · exact Point432Conclusion.end_to_end A matching
  · exact Point826Conclusion.end_to_end A matching
  · exact Point901Conclusion.end_to_end A matching
  · exact Point1810Conclusion.end_to_end A matching
  · exact Point433Conclusion.end_to_end A matching
  · exact Point888Conclusion.end_to_end A matching

theorem resolved : ∀ k ∈ additions.toFinset, PermanentKey k := by
  intro k hk B signs
  exact end_to_end B ⟨k,List.mem_append.mpr (.inr (List.mem_toFinset.mp hk)),Equiv.refl _,signs⟩

theorem subset_remainder : additions.toFinset ⊆ Progress060.rest := by
  intro k hk
  obtain ⟨inside, outside⟩ := fresh.2.2 k (List.mem_toFinset.mp hk)
  unfold Progress060.keys at outside
  refine Finset.mem_sdiff.mpr ⟨?_,fun h =>
    outside (List.mem_append.mpr (.inr (List.mem_toFinset.mp h)))⟩
  have prev : k ∉ Progress030.keys := fun h => outside (List.mem_append.mpr (.inl h))
  unfold Progress030.keys at prev
  refine Finset.mem_sdiff.mpr ⟨?_,fun h =>
    prev (List.mem_append.mpr (.inr (List.mem_toFinset.mp h)))⟩
  have old : k ∉ BatchProgress003.keys := fun h => prev (List.mem_append.mpr (.inl h))
  unfold BatchProgress003.keys at old
  refine Finset.mem_sdiff.mpr ⟨?_,fun h =>
    old (List.mem_append.mpr (.inr (List.mem_toFinset.mp h)))⟩
  exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr inside,fun h =>
    old (List.mem_append.mpr (.inl (List.mem_toFinset.mp h)))⟩

def rest : Finset Key := Progress060.rest \ additions.toFinset

theorem remaining_count : rest.card = 397 := by
  unfold rest
  rw [Finset.card_sdiff_of_subset subset_remainder, Progress060.remaining_count,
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
    (∀ k ∈ Progress060.rest, PermanentKey k) ↔ ∀ k ∈ rest, PermanentKey k :=
  remove_additions Progress060.rest

open Lean Elab Command in
run_cmd do
  for decl in #[``fresh, ``checked, ``distinct_orbits, ``end_to_end, ``resolved, ``subset_remainder, ``remaining_count, ``remove_additions, ``cohort_iff] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.ExtendedCohort
