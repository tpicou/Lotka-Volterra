import Maths.SixSpeciesClassification.Hybrid.YieldPairLink
import Maths.SixSpeciesClassification.Hybrid.YieldTwinSection

namespace Maths.SixSpeciesClassification.Hybrid.Coverage.YieldTwinLink
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

open YieldTwinSection (selected proved)

def otherLeft := YieldPairLink.otherLeft.filter (fun j => decide (j ∉ selected))

theorem other_count : otherLeft.length = 424 := by decide +kernel

theorem selected_filter :
    YieldPairLink.otherLeft.filter (fun j => decide (j ∈ selected)) = selected := by
  decide +kernel

theorem other_mem (j : Fin 551) :
    j ∈ otherLeft ↔ j ∈ YieldPairLink.otherLeft ∧ j ∉ selected := by
  simp only [otherLeft, List.mem_filter, decide_eq_true_eq]

theorem checked_iff : Assembly.Checked YieldPairLink.otherLeft ↔ Assembly.Checked otherLeft :=
  SmallElevenLink.checked_filter_iff selected YieldPairLink.otherLeft proved

theorem extend_other (rest : Assembly.Checked otherLeft) :
    Assembly.Checked YieldPairLink.otherLeft :=
  checked_iff.mpr rest

open Lean Elab Command in
run_cmd do
  for decl in #[``other_count, ``selected_filter, ``other_mem, ``checked_iff, ``extend_other] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.YieldTwinLink
