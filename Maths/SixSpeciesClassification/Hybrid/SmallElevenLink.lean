import Maths.SixSpeciesClassification.Hybrid.StrongNextEightLink
import Maths.SixSpeciesClassification.Hybrid.SmallElevenSection

namespace Maths.SixSpeciesClassification.Hybrid.Coverage.SmallElevenLink
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

open SmallElevenSection (selected proved)

/-- Remove exactly the indices already checked. This works for any order. -/
theorem checked_filter_iff (known prior : List (Fin 551)) (certified : Assembly.Checked known) :
    Assembly.Checked prior ↔
      Assembly.Checked (prior.filter (fun j => decide (j ∉ known))) := by
  constructor
  · intro complete j hj
    exact complete j (List.mem_filter.mp hj).1
  · intro rest j hj
    by_cases used : j ∈ known
    · exact certified j used
    · exact rest j (List.mem_filter.mpr ⟨hj, by simp [used]⟩)

def otherLeft := StrongNextEightLink.otherLeft.filter (fun j => decide (j ∉ selected))

theorem other_count : otherLeft.length = 468 := by decide +kernel

/-- The selected subsequence appears with precisely these entries and in this order. -/
theorem selected_filter :
    StrongNextEightLink.otherLeft.filter (fun j => decide (j ∈ selected)) = selected := by
  decide +kernel

theorem other_mem (j : Fin 551) :
    j ∈ otherLeft ↔ j ∈ StrongNextEightLink.otherLeft ∧ j ∉ selected := by
  simp only [otherLeft, List.mem_filter, decide_eq_true_eq]

theorem checked_iff : Assembly.Checked StrongNextEightLink.otherLeft ↔ Assembly.Checked otherLeft :=
  checked_filter_iff selected StrongNextEightLink.otherLeft proved

theorem extend_other (rest : Assembly.Checked otherLeft) :
    Assembly.Checked StrongNextEightLink.otherLeft :=
  checked_iff.mpr rest

open Lean Elab Command in
run_cmd do
  for decl in #[``checked_filter_iff, ``other_count, ``selected_filter, ``other_mem, ``checked_iff, ``extend_other] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.SmallElevenLink
