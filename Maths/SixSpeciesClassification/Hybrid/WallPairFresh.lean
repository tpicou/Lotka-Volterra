import Maths.SixSpeciesClassification.Hybrid.WallPairKeys
import Maths.SixSpeciesClassification.Hybrid.Progress126

/-! Identify all 25 assignments against the existing Lean pending sets. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.ProgressPair
open Points (Key PermanentKey)
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def added : Finset Key := WallPair.keys.toFinset
def pending : Finset Key := Progress1435.pending \ added
def extraLeft : Finset Key := Progress2028.extraLeft \ Wall421Keys.extraKeys.toFinset

theorem added_count : added.card = 25 :=
  (List.toFinset_card_of_nodup WallPair.checked.2).trans WallPair.checked.1

theorem separate : ∀ k ∈ WallPair.keys,
    k ∉ WallTrioKeys.keys ∧ k ∉ Wall2028Keys.keys ∧ k ∉ Wall1435Keys.keys := by
  decide +kernel

theorem extra_status : ∀ k ∈ Wall421Keys.extraKeys, k ∈ Extra.splitRows ∧
    k ∉ ExtraWeak11.keys ∧ k ∉ WallExtra16.keys ∧ k ∉ ProgressTrio.extraKeys ∧
    k ∉ Wall2028Keys.extraKeys := by
  decide +kernel

theorem extra_fresh : Wall421Keys.extraKeys.toFinset ⊆ Progress2028.extraLeft := by
  intro k hk
  obtain ⟨inside,old,prior,trio,prev⟩ := extra_status k (List.mem_toFinset.mp hk)
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
    ⟨List.mem_toFinset.mpr inside,fun h => old (List.mem_toFinset.mp h)⟩,
    fun h => prior (List.mem_toFinset.mp h)⟩,fun h => trio (List.mem_toFinset.mp h)⟩,
    fun h => prev (List.mem_toFinset.mp h)⟩

theorem added_subset : added ⊆ Progress1435.pending := by
  intro k hk
  have h : k ∈ WallPair.keys := List.mem_toFinset.mp hk
  obtain ⟨a,b,c⟩ := separate k h
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨?_,
    fun hm => a (List.mem_toFinset.mp hm)⟩,fun hm => b (List.mem_toFinset.mp hm)⟩,
    fun hm => c (List.mem_toFinset.mp hm)⟩
  rw [WallPair.split] at h
  rcases List.mem_append.mp h with h|h
  · have hi : k ∈ Outer66.keysA := by
      rcases List.mem_append.mp h with u|v
      · exact Wall1201Keys.in_keysA k u
      · exact Wall421Keys.in_keysA k v
    have hkeys : k ∈ Outer66.keys := List.mem_append.mpr (.inl hi)
    have hrem := Outer66.checked_partition.2.2.2.2.2.1 k (List.mem_append.mpr (.inl hkeys))
    exact Progress1435.earlier (List.mem_toFinset.mpr hrem)
  · have old := (Finset.mem_sdiff.mp (extra_fresh (List.mem_toFinset.mpr h))).1
    obtain ⟨ins,notOld⟩ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp old).1
    exact Finset.mem_sdiff.mpr ⟨Progress159.extra_subset ins,notOld⟩

theorem pending_count : pending.card = 935 := by
  rw [pending,Finset.card_sdiff_of_subset added_subset,Progress1435.pending_count,added_count]

theorem extra_count : extraLeft.card = 410 := by
  rw [extraLeft,Finset.card_sdiff_of_subset extra_fresh,Progress2028.extra_count,
    List.toFinset_card_of_nodup Wall421Keys.sizes.2.2,Wall421Keys.sizes.2.1]

def outer : List Key := Progress1435.outer.filter fun k =>
  decide (k ≠ (Wall1201Keys.arcs,Wall1201Keys.negatives) ∧ k ≠ (Wall421Keys.arcs,Wall421Keys.negatives))

theorem panel_count : outer.length = 11 ∧ outer.Nodup := by decide +kernel

open Lean Elab Command in
run_cmd do
  for decl in #[``added_count, ``separate, ``extra_status, ``extra_fresh, ``added_subset, ``pending_count, ``extra_count, ``panel_count] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.ProgressPair
