import Maths.SixSpeciesClassification.Hybrid.Progress1347
import Maths.SixSpeciesClassification.Hybrid.WallExtra16
import Maths.SixSpeciesClassification.Hybrid.Wall159

/-! Sixteen further signed keys have assignments to the two proved
templates. They lie in the 557-key list, outside both the earlier
108-key segment and the determinant panel. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Progress159
open Points (Key PermanentKey)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def added : Finset Key := WallExtra16.keys.toFinset
def extraLeft : Finset Key := Extra.extraLeft \ added
def pending : Finset Key := Progress1347.pending \ added

theorem added_count : added.card = 16 :=
  (List.toFinset_card_of_nodup WallExtra16.checked.2).trans WallExtra16.checked.1

/-- Check the exact signed pairs against a 35-key suffix and the earlier
108 keys. None of the large derived finsets needs to be evaluated. -/
theorem checked_suffix : ∀ k ∈ WallExtra16.keys,
    k ∈ Extra.splitRows.drop 522 ∧ k ∉ ExtraWeak11.keys := by
  decide +kernel

theorem included : added ⊆ Extra.extraLeft := by
  intro k hk
  obtain ⟨tail,fresh⟩ := checked_suffix k (List.mem_toFinset.mp hk)
  have mem : k ∈ Extra.splitRows.take 522 ++ Extra.splitRows.drop 522 :=
    List.mem_append.mpr (.inr tail)
  rw [List.take_append_drop] at mem
  exact Finset.mem_sdiff.mpr
    ⟨List.mem_toFinset.mpr mem, fun h => fresh (List.mem_toFinset.mp h)⟩

/-- All unprocessed keys in this list survive the earlier cohort and
determinant deductions, by the existing disjoint partitions. -/
theorem extra_subset : Extra.extraLeft ⊆ Progress1347.pending := by
  intro k hk
  obtain ⟨inSplit,old⟩ := Finset.mem_sdiff.mp hk
  have noCohort : k ∉ Points.cohortRemainder :=
    Finset.disjoint_left.mp Extra.split_disjoint_cohort inSplit
  have noDet : k ∉ Extra.determinantRows.toFinset := by
    intro det
    apply Finset.disjoint_left.mp Extra.partition_remaining.2 inSplit
    rw [Extra.forest_partition.1,Extra.outside_packet_partition]
    exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inl det)))
  have initial : k ∈ Extra.pending :=
    Finset.mem_sdiff.mpr ⟨Extra.split_subset_frontier inSplit,old⟩
  have first : k ∈ BatchProgress003.pending :=
    Finset.mem_sdiff.mpr ⟨initial,fun h => noCohort (BatchProgress003.subset_remainder h)⟩
  have second : k ∈ Progress414.pending :=
    Finset.mem_sdiff.mpr ⟨first,fun h => noDet (Progress414.included h)⟩
  have third : k ∈ Progress030.pending :=
    Finset.mem_sdiff.mpr ⟨second,fun h =>
      noCohort (Finset.mem_sdiff.mp (Progress030.subset_remainder h)).1⟩
  exact Finset.mem_sdiff.mpr ⟨third,fun h =>
    noDet (Finset.mem_sdiff.mp (Progress1347.included h)).1⟩

theorem added_subset : added ⊆ Progress1347.pending :=
  included.trans extra_subset

theorem extra_count : extraLeft.card = 433 := by
  unfold extraLeft
  rw [Finset.card_sdiff_of_subset included,Extra.counts.1,added_count]

theorem pending_count : pending.card = 1157 := by
  unfold pending
  rw [Finset.card_sdiff_of_subset added_subset,Progress1347.pending_count,added_count]

private theorem remove_added (ks : Finset Key) :
    (∀ k ∈ ks, PermanentKey k) ↔ ∀ k ∈ ks \ added, PermanentKey k := by
  constructor
  · exact fun h k hk => h k (Finset.mem_sdiff.mp hk).1
  · intro h k hk
    by_cases present : k ∈ added
    · exact WallExtra16.resolved k (List.mem_toFinset.mp present)
    · exact h k (Finset.mem_sdiff.mpr ⟨hk,present⟩)

theorem extra_iff :
    (∀ k ∈ Extra.extraLeft, PermanentKey k) ↔ ∀ k ∈ extraLeft, PermanentKey k :=
  remove_added Extra.extraLeft

theorem required_iff_pending :
    Points.Required ↔ ∀ k ∈ pending, PermanentKey k :=
  Progress1347.required_iff_pending.trans (remove_added Progress1347.pending)

theorem criterion_of_pending
    (five : Assembly.Checked Progress1347.fiveLeft)
    (other : Assembly.Checked Assembly.otherIndices)
    (points : ∀ k ∈ pending, PermanentKey k) :
    CriterionSuffices :=
  Progress1347.criterion_of_pending five other
    (Progress1347.required_iff_pending.mp (required_iff_pending.mpr points))

theorem criterion_of_groups
    (five : Assembly.Checked Progress1347.fiveLeft)
    (other : Assembly.Checked Assembly.otherIndices)
    (additional : ∀ k ∈ extraLeft, PermanentKey k)
    (cohort : ∀ k ∈ Progress030.rest, PermanentKey k)
    (panel : ∀ k ∈ WallPanel.panel.tail.tail, WallOptional.Excludes k)
    (portfolio : WallInput.Required (Portfolio2028.arcs,Portfolio2028.negatives))
    (outer : Outer66.Required)
    (remaining : Extra.Resolves Outer66.remaining) :
    CriterionSuffices :=
  Progress1347.criterion_of_groups five other (extra_iff.mpr additional) cohort
    panel portfolio outer remaining

open Lean Elab Command in
run_cmd do
  for decl in #[``added_count, ``checked_suffix, ``included, ``extra_subset, ``added_subset,
      ``extra_count, ``pending_count, ``extra_iff, ``required_iff_pending,
      ``criterion_of_pending, ``criterion_of_groups] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Progress159
