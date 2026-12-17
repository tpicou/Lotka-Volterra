import Maths.SixSpeciesClassification.Hybrid.Portfolio91Keys
import Maths.SixSpeciesClassification.Hybrid.EightEnd91
import Maths.SixSpeciesClassification.Hybrid.CBCohort

/-! The point 91 wall input supplies six new assignments. Three of them
extend the 680-key cohort. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage
open Maths.Counterexample CondensedFacetTransport
open Points (Key PermanentKey)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Portfolio91Keys

theorem resolved : Extra.Resolves keys :=
  resolved_of_required EightTrace91.required

theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,h⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved k hk _ h)

theorem six :
    keys.length = 6 ∧ keys.Nodup ∧
    (∀ k ∈ keys, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    (∀ (B : Interaction) (k : Key), k ∈ keys → ∀ l ∈ keys,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l) ∧
    ∀ A : Interaction, (∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) →
      Maths.LotkaVolterra.QualitativelyPermanent A :=
  ⟨checked.1,checked.2,distinct_orbits.2.2.1,orbit_unique,end_to_end⟩

end Portfolio91Keys

namespace Portfolio91Cohort

def additions : List Key := Portfolio91Keys.cohort

def keys : List Key := CBCohort.keys ++ additions

theorem fresh : additions.length = 3 ∧ additions.Nodup ∧
    ∀ k ∈ additions, k ∈ CertificateOrbits.keys ∧ k ∉ CBCohort.keys := by
  decide +kernel

theorem checked : keys.length = 301 ∧ keys.Nodup ∧
    ∀ k ∈ keys, k ∈ CertificateOrbits.keys := by
  unfold keys
  refine ⟨?_, List.nodup_append.mpr ⟨CBCohort.checked.2.1, fresh.2.1, ?_⟩, ?_⟩
  · rw [List.length_append, CBCohort.checked.1, fresh.1]
  · intro a ha b hb eq
    subst a
    exact (fresh.2.2 b hb).2 ha
  · intro k hk
    rcases List.mem_append.mp hk with h | h
    · exact CBCohort.checked.2.2 k h
    · exact (fresh.2.2 k h).1

theorem distinct_orbits :
    keys.length = 301 ∧ keys.Nodup ∧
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
  · exact CBCohort.end_to_end A ⟨k,old,matching⟩
  exact Portfolio91Keys.end_to_end A
    ⟨k,(Portfolio91Keys.split_keys.2.1 k additional).1,matching⟩

theorem resolved : ∀ k ∈ additions.toFinset, PermanentKey k := by
  intro k hk B signs
  exact end_to_end B ⟨k,List.mem_append.mpr (.inr (List.mem_toFinset.mp hk)),Equiv.refl _,signs⟩

theorem subset_remainder : additions.toFinset ⊆ CBCohort.rest := by
  intro k hk
  obtain ⟨inside, outside⟩ := fresh.2.2 k (List.mem_toFinset.mp hk)
  unfold CBCohort.keys at outside
  refine Finset.mem_sdiff.mpr ⟨?_,fun h =>
    outside (List.mem_append.mpr (.inr (List.mem_toFinset.mp h)))⟩
  have last : k ∉ IsolatedCohort.keys := fun h => outside (List.mem_append.mpr (.inl h))
  unfold IsolatedCohort.keys at last
  refine Finset.mem_sdiff.mpr ⟨?_,fun h =>
    last (List.mem_append.mpr (.inr (List.mem_toFinset.mp h)))⟩
  have prior : k ∉ ExtendedCohort.keys := fun h => last (List.mem_append.mpr (.inl h))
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

def rest : Finset Key := CBCohort.rest \ additions.toFinset

theorem remaining_count : rest.card = 379 := by
  unfold rest
  rw [Finset.card_sdiff_of_subset subset_remainder, CBCohort.remaining_count,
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
    (∀ k ∈ CBCohort.rest, PermanentKey k) ↔ ∀ k ∈ rest, PermanentKey k :=
  remove_additions CBCohort.rest

end Portfolio91Cohort

open Lean Elab Command in
run_cmd do
  for decl in #[``Portfolio91Keys.resolved, ``Portfolio91Keys.end_to_end, ``Portfolio91Keys.six, ``Portfolio91Cohort.fresh, ``Portfolio91Cohort.checked, ``Portfolio91Cohort.distinct_orbits, ``Portfolio91Cohort.end_to_end, ``Portfolio91Cohort.resolved, ``Portfolio91Cohort.subset_remainder, ``Portfolio91Cohort.remaining_count, ``Portfolio91Cohort.remove_additions, ``Portfolio91Cohort.cohort_iff] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage
