import Maths.SixSpeciesClassification.Hybrid.WallPanel
import Maths.SixSpeciesClassification.Hybrid.AdaptiveSplit

/-! The determinant certificates have to exclude the real weak-graph
witness on the 18 upper masks. Every signed permutation and deletion
needed for the 336 point keys is checked here and in WallPanel. -/
namespace Maths.SixSpeciesClassification.Hybrid.WallPanel
open Coverage.Extra

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem assigned_keys : rows.map (fun p => p.2.key) = determinantRows := by
  decide +kernel

theorem determinant_resolved (exclude : Required) : Resolves determinantRows := by
  rw [← assigned_keys]
  exact resolved exclude

open Lean Elab Command in
run_cmd do
  for decl in #[``assigned_keys,``determinant_resolved] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.WallPanel
