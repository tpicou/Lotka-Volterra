import Maths.SixSpeciesClassification.Hybrid.Progress552
import Maths.SixSpeciesClassification.Hybrid.Wall1435Keys

/-! The sixteen signed keys at point 1435 are still pending after point 2028. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Progress1435
open Points (Key PermanentKey)
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def added : Finset Key := Wall1435Keys.keys.toFinset
def pending : Finset Key := Progress2028.pending \ added

theorem added_count : added.card = 16 :=
  (List.toFinset_card_of_nodup Wall1435Keys.checked.2).trans Wall1435Keys.checked.1

theorem earlier : Portfolio2028.remaining.toFinset ⊆ Progress159.pending := by
  intro k hk
  have hp := Portfolio2028.checked_partition.2.2.2.1 k
    (List.mem_append.mpr (.inr (List.mem_toFinset.mp hk)))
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

theorem separate : ∀ k ∈ Wall1435Keys.keys, k ∉ WallTrioKeys.keys ∧ k ∉ Wall2028Keys.keys := by
  decide +kernel

theorem added_subset : added ⊆ Progress2028.pending := by
  intro k hk
  have h := List.mem_toFinset.mp hk
  have hi := Wall1435Keys.in_keysA k h
  have hkeys : k ∈ Outer66.keys := List.mem_append.mpr (.inl hi)
  have hrem := Outer66.checked_partition.2.2.2.2.2.1 k (List.mem_append.mpr (.inl hkeys))
  obtain ⟨a,b⟩ := separate k h
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨earlier (List.mem_toFinset.mpr hrem),
    fun hm => a (List.mem_toFinset.mp hm)⟩,fun hm => b (List.mem_toFinset.mp hm)⟩

theorem pending_count : pending.card = 960 := by
  rw [pending,Finset.card_sdiff_of_subset added_subset,Progress2028.pending_count,added_count]

def outer : List Key := Outer66.panel.filter fun k =>
  decide (k ≠ (Wall1435Keys.arcs,Wall1435Keys.negatives))

theorem panel_count : outer.length = 13 ∧ outer.Nodup := by decide +kernel

open Lean Elab Command in
run_cmd do
  for decl in #[``added_count,``earlier,``separate,``added_subset,``pending_count,``panel_count] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Progress1435
