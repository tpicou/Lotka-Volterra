import Maths.SixSpeciesClassification.Hybrid.WallPanel
import Maths.SixSpeciesClassification.Hybrid.MinorDictionary414

/-! Select every assignment whose optional mask is exactly that of 414.
Both signs and both directions of the permutation were checked by WallPanel. -/
namespace Maths.SixSpeciesClassification.Hybrid.Wall414
open Maths.Counterexample
open Coverage.Points (Key PermanentKey)
open MinorDictionary414 (key)
open CondensedFacetTransport (Realizes signed)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def keys : List Key :=
  (WallPanel.rows.filter (fun p => p.1 == key)).map (fun p => p.2.key)

theorem checked : keys.length = 95 ∧ keys.Nodup := by decide +kernel

theorem includes_template : key ∈ keys ∧ Coverage.Points.representative 414 = key := by
  decide +kernel

theorem member {k : Key} (hk : k ∈ keys) :
    k ∈ WallPanel.rows.map (fun p => p.2.key) := by
  obtain ⟨p,hp,e⟩ := List.mem_map.mp hk
  exact List.mem_map.mpr ⟨p,(List.mem_filter.mp hp).1,e⟩

theorem cycles : GraphDecision.cycleAccepts (signed key.1 key.2) = true :=
  WallPanel.cycles key (by decide +kernel)

theorem resolve (h : WallOptional.Excludes key) : Coverage.Extra.Resolves keys := by
  intro k hk
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hk
  obtain ⟨hr,eq⟩ := List.mem_filter.mp hp
  have bound := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp WallPanel.aligned p hr)).2
  have same : p.1 = key := eq_of_beq eq
  rw [same] at bound
  exact WallOptional.of_assignment bound cycles h

theorem panel_tail (h : WallOptional.Excludes key)
    (other : ∀ k ∈ WallPanel.panel.tail, WallOptional.Excludes k) : WallPanel.Required := by
  intro k hk
  have cons : WallPanel.panel = key :: WallPanel.panel.tail := by decide +kernel
  rw [cons] at hk
  rcases List.mem_cons.mp hk with rfl | m
  · exact h
  · exact other k m

theorem tail_count : WallPanel.panel.tail.length = 17 := by decide +kernel

open Lean Elab Command in
run_cmd do
  for decl in #[``checked, ``includes_template, ``member, ``cycles, ``resolve, ``panel_tail, ``tail_count] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Wall414
