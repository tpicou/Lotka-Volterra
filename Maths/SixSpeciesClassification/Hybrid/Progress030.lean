import Maths.SixSpeciesClassification.Hybrid.Progress414
import Maths.SixSpeciesClassification.Hybrid.Point887Conclusion
import Maths.SixSpeciesClassification.Hybrid.Point899Conclusion
import Maths.SixSpeciesClassification.Hybrid.Point1809Conclusion

/-! Three additional cohort classes follow from the joint zero-growth test
on mask 30. Their exact signed keys are disjoint from the determinant panel.
The two criterion implications retain all remaining hypotheses. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Progress030
open Maths.Counterexample CondensedFacetTransport
open Points (Key PermanentKey)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def additions : List Key :=
  [Point887Conclusion.key, Point899Conclusion.key, Point1809Conclusion.key]

def keys : List Key := BatchProgress003.keys ++ additions

theorem fresh : additions.length = 3 ∧ additions.Nodup ∧
    ∀ k ∈ additions, k ∈ CertificateOrbits.keys ∧ k ∉ BatchProgress003.keys := by
  decide +kernel

theorem checked : keys.length = 273 ∧ keys.Nodup ∧
    ∀ k ∈ keys, k ∈ CertificateOrbits.keys := by
  unfold keys
  refine ⟨?_, List.nodup_append.mpr ⟨BatchProgress003.checked.2.1, fresh.2.1, ?_⟩, ?_⟩
  · rw [List.length_append, BatchProgress003.checked.1, fresh.1]
  · intro a ha b hb eq
    subst a
    exact (fresh.2.2 b hb).2 ha
  · intro k hk
    rcases List.mem_append.mp hk with h | h
    · exact BatchProgress003.checked.2.2 k h
    · exact (fresh.2.2 k h).1

theorem distinct_orbits :
    keys.length = 273 ∧ keys.Nodup ∧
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
  · exact BatchProgress003.end_to_end A ⟨k,old,matching⟩
  rcases List.mem_cons.mp additional with rfl | tail
  · exact Point887Conclusion.end_to_end A matching
  rcases List.mem_cons.mp tail with rfl | last
  · exact Point899Conclusion.end_to_end A matching
  obtain rfl := List.mem_singleton.mp last
  exact Point1809Conclusion.end_to_end A matching

theorem resolved : ∀ k ∈ additions.toFinset, PermanentKey k := by
  intro k hk B signs
  exact end_to_end B ⟨k,List.mem_append.mpr (.inr (List.mem_toFinset.mp hk)),Equiv.refl _,signs⟩

theorem subset_remainder : additions.toFinset ⊆ BatchProgress003.rest := by
  intro k hk
  obtain ⟨inside, outside⟩ := fresh.2.2 k (List.mem_toFinset.mp hk)
  unfold BatchProgress003.keys at outside
  refine Finset.mem_sdiff.mpr ⟨?_,fun h =>
    outside (List.mem_append.mpr (.inr (List.mem_toFinset.mp h)))⟩
  exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr inside,fun h =>
    outside (List.mem_append.mpr (.inl (List.mem_toFinset.mp h)))⟩

def rest : Finset Key := BatchProgress003.rest \ additions.toFinset

theorem remaining_count : rest.card = 407 := by
  unfold rest
  rw [Finset.card_sdiff_of_subset subset_remainder, BatchProgress003.remaining_count,
    List.toFinset_card_of_nodup fresh.2.1, fresh.1]

private theorem remove_additions (ks : Finset Key) :
    (∀ k ∈ ks, PermanentKey k) ↔ ∀ k ∈ ks \ additions.toFinset, PermanentKey k := by
  constructor
  · exact fun h k hk => h k (Finset.mem_sdiff.mp hk).1
  · intro h k hk
    by_cases present : k ∈ additions.toFinset
    · exact resolved k present
    · exact h k (Finset.mem_sdiff.mpr ⟨hk,present⟩)

theorem cohort_iff :
    (∀ k ∈ BatchProgress003.rest, PermanentKey k) ↔ ∀ k ∈ rest, PermanentKey k :=
  remove_additions BatchProgress003.rest

private theorem determinant_outside : Extra.determinantRows.toFinset ⊆ Extra.outsideAfterForest := by
  intro k hk
  rw [Extra.outside_packet_partition]
  exact Finset.mem_union.mpr (.inl hk)

theorem cohort_subset : BatchProgress003.rest ⊆ Progress414.pending := by
  intro k hk
  obtain ⟨hc, old⟩ := Finset.mem_sdiff.mp hk
  have initial : k ∈ Extra.pending :=
    Finset.mem_sdiff.mpr ⟨CohortFrontier003.cohort_subset hc,
      fun h => Finset.disjoint_left.mp Extra.split_disjoint_cohort (Extra.applied_subset h) hc⟩
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨initial,old⟩,fun h =>
    Finset.disjoint_left.mp Extra.forest_partition.2 hc (determinant_outside (Progress414.included h))⟩

theorem fresh_subset : additions.toFinset ⊆ Progress414.pending :=
  subset_remainder.trans cohort_subset

def pending : Finset Key := Progress414.pending \ additions.toFinset

theorem pending_count : pending.card = 1221 := by
  unfold pending
  rw [Finset.card_sdiff_of_subset fresh_subset, Progress414.pending_count,
    List.toFinset_card_of_nodup fresh.2.1, fresh.1]

theorem required_iff_pending :
    Points.Required ↔ ∀ k ∈ pending, PermanentKey k :=
  Progress414.required_iff_pending.trans (remove_additions Progress414.pending)

/-- The entire determinant remainder survives the three new cohort proofs. -/
theorem determinant_subset :
    Extra.determinantRows.toFinset \ Progress414.added ⊆ pending := by
  intro k hk
  obtain ⟨det,unresolved⟩ := Finset.mem_sdiff.mp hk
  have outside := determinant_outside det
  have post : k ∈ Extra.afterForest := by
    rw [Extra.forest_partition.1]
    exact Finset.mem_union.mpr (.inr outside)
  have remaining : k ∈ Extra.remainingKeys := by
    rw [Extra.partition_remaining.1]
    exact Finset.mem_union.mpr (.inr post)
  have frontier : k ∈ Extra.frontier :=
    Finset.mem_sdiff.mpr ⟨remaining,Finset.disjoint_left.mp Extra.packet_disjoint.1 det⟩
  have initial : k ∈ Extra.pending :=
    Finset.mem_sdiff.mpr ⟨frontier,fun h =>
      Finset.disjoint_left.mp Extra.partition_remaining.2 (Extra.applied_subset h) post⟩
  have earlier : k ∈ BatchProgress003.pending :=
    Finset.mem_sdiff.mpr ⟨initial,fun h =>
      Finset.disjoint_left.mp Extra.forest_partition.2 (BatchProgress003.subset_remainder h) outside⟩
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨earlier,unresolved⟩,fun h =>
    Finset.disjoint_left.mp Extra.forest_partition.2
      (Finset.mem_sdiff.mp (subset_remainder h)).1 outside⟩

theorem criterion_of_pending
    (five : Assembly.Checked Progress414.fiveLeft)
    (other : Assembly.Checked Assembly.otherIndices)
    (points : ∀ k ∈ pending, PermanentKey k) :
    CriterionSuffices :=
  Progress414.criterion_of_pending five other
    (Progress414.required_iff_pending.mp (required_iff_pending.mpr points))

theorem criterion_of_groups
    (five : Assembly.Checked Progress414.fiveLeft)
    (other : Assembly.Checked Assembly.otherIndices)
    (additional : ∀ k ∈ Extra.extraLeft, PermanentKey k)
    (cohort : ∀ k ∈ rest, PermanentKey k)
    (panel : ∀ k ∈ WallPanel.panel.tail, WallOptional.Excludes k)
    (portfolio : WallInput.Required (Portfolio2028.arcs,Portfolio2028.negatives))
    (outer : Outer66.Required)
    (remaining : Extra.Resolves Outer66.remaining) :
    CriterionSuffices :=
  Progress414.criterion_of_groups five other additional (cohort_iff.mpr cohort)
    panel portfolio outer remaining

open Lean Elab Command in
run_cmd do
  for decl in #[``fresh,``checked,``distinct_orbits,``end_to_end,``resolved,``subset_remainder,
      ``remaining_count,``cohort_iff,``cohort_subset,``fresh_subset,``pending_count,
      ``required_iff_pending,``determinant_subset,``criterion_of_pending,``criterion_of_groups] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Progress030
