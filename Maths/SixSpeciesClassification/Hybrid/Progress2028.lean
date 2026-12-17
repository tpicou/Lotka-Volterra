import Maths.SixSpeciesClassification.Hybrid.Wall2028Permanent
import Maths.SixSpeciesClassification.Hybrid.Wall2028Fresh

/-! After the 48 portfolio placements and 17 further matches. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Progress2028
open Points (Key PermanentKey)

set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

def added : Finset Key := Wall2028Keys.keys.toFinset
def pending : Finset Key := ProgressTrio.pending \ added
def extraLeft : Finset Key := ProgressTrio.extraLeft \ Wall2028Keys.extraKeys.toFinset

theorem added_count : added.card = 65 :=
  (List.toFinset_card_of_nodup Wall2028Keys.checked.2).trans Wall2028Keys.checked.1

theorem earlier : Portfolio2028.keys.toFinset ⊆ Progress159.pending := by
  intro k hk
  have hp := Portfolio2028.checked_partition.2.2.2.1 k
    (List.mem_append.mpr (.inl (List.mem_toFinset.mp hk)))
  have port := List.mem_toFinset.mpr hp
  have noDet := Finset.disjoint_right.mp Extra.packet_disjoint.2.1 port
  have outside : k ∈ Extra.outsideAfterForest := by
    rw [Extra.outside_packet_partition]
    exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inr port)))
  have post : k ∈ Extra.afterForest := by
    rw [Extra.forest_partition.1]
    exact Finset.mem_union.mpr (.inr outside)
  have remaining : k ∈ Extra.remainingKeys := by
    rw [Extra.partition_remaining.1]
    exact Finset.mem_union.mpr (.inr post)
  have frontier : k ∈ Extra.frontier :=
    Finset.mem_sdiff.mpr ⟨remaining,Finset.disjoint_right.mp Extra.packet_disjoint.2.2 port⟩
  have noSplit := Finset.disjoint_right.mp Extra.partition_remaining.2 post
  have noCohort := Finset.disjoint_right.mp Extra.forest_partition.2 outside
  have initial : k ∈ Extra.pending :=
    Finset.mem_sdiff.mpr ⟨frontier,fun h => noSplit (Extra.applied_subset h)⟩
  have first : k ∈ BatchProgress003.pending :=
    Finset.mem_sdiff.mpr ⟨initial,fun h => noCohort (BatchProgress003.subset_remainder h)⟩
  have second : k ∈ Progress414.pending :=
    Finset.mem_sdiff.mpr ⟨first,fun h => noDet (Progress414.included h)⟩
  have third : k ∈ Progress030.pending :=
    Finset.mem_sdiff.mpr ⟨second,fun h =>
      noCohort (Finset.mem_sdiff.mp (Progress030.subset_remainder h)).1⟩
  have fourth : k ∈ Progress1347.pending :=
    Finset.mem_sdiff.mpr ⟨third,fun h =>
      noDet (Finset.mem_sdiff.mp (Progress1347.included h)).1⟩
  exact Finset.mem_sdiff.mpr ⟨fourth,fun h =>
    noSplit (Finset.mem_sdiff.mp (Progress159.included h)).1⟩

theorem added_subset : added ⊆ ProgressTrio.pending := by
  intro k hk
  have mem := List.mem_toFinset.mp hk
  refine Finset.mem_sdiff.mpr ⟨?_,fun h => Wall2028Keys.trio_disjoint k mem (List.mem_toFinset.mp h)⟩
  rcases List.mem_append.mp mem with h|h
  · exact earlier (List.mem_toFinset.mpr h)
  · have prev := (Finset.mem_sdiff.mp (Wall2028Keys.extra_fresh (List.mem_toFinset.mpr h))).1
    obtain ⟨ins,notOld⟩ := Finset.mem_sdiff.mp prev
    exact Finset.mem_sdiff.mpr ⟨Progress159.extra_subset ins,notOld⟩

theorem pending_count : pending.card = 976 := by
  rw [pending,Finset.card_sdiff_of_subset added_subset,ProgressTrio.pending_count,added_count]

theorem extra_count : extraLeft.card = 412 := by
  rw [extraLeft,Finset.card_sdiff_of_subset Wall2028Keys.extra_fresh,ProgressTrio.extra_count,
    List.toFinset_card_of_nodup Wall2028Keys.extra_checked.2,Wall2028Keys.extra_checked.1]

theorem required_iff_pending :
    Points.Required ↔ ∀ k ∈ pending, PermanentKey k := by
  rw [ProgressTrio.required_iff_pending]
  constructor
  · exact fun h k hk => h k (Finset.mem_sdiff.mp hk).1
  · intro h k hk
    by_cases mem : k ∈ added
    · exact Wall2028.resolved k (List.mem_toFinset.mp mem)
    · exact h k (Finset.mem_sdiff.mpr ⟨hk,mem⟩)

theorem criterion_of_pending
    (five : Assembly.Checked Progress1347.fiveLeft)
    (other : Assembly.Checked Assembly.otherIndices)
    (points : ∀ k ∈ pending, PermanentKey k) :
    CriterionSuffices :=
  ProgressTrio.criterion_of_pending five other
    (ProgressTrio.required_iff_pending.mp (required_iff_pending.mpr points))

theorem criterion_of_groups
    (five : Assembly.Checked Progress1347.fiveLeft)
    (other : Assembly.Checked Assembly.otherIndices)
    (additional : ∀ k ∈ extraLeft, PermanentKey k)
    (cohort : ∀ k ∈ Progress030.rest, PermanentKey k)
    (determinants : ∀ k ∈ ProgressTrio.panel, WallOptional.Excludes k)
    (outer : Outer66.Required)
    (remaining : Extra.Resolves Outer66.remaining) :
    CriterionSuffices := by
  apply ProgressTrio.criterion_of_groups five other _ cohort determinants Wall2028.required outer remaining
  intro k hk
  by_cases mem : k ∈ Wall2028Keys.extraKeys.toFinset
  · exact Wall2028.resolved k (List.mem_append.mpr (.inr (List.mem_toFinset.mp mem)))
  · exact additional k (Finset.mem_sdiff.mpr ⟨hk,mem⟩)

open Lean Elab Command in
run_cmd do
  for decl in #[``added_count,``earlier,``added_subset,``pending_count,``extra_count,``required_iff_pending,``criterion_of_pending,``criterion_of_groups] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Progress2028
