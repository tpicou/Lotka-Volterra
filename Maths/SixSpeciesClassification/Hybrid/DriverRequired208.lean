import Maths.SixSpeciesClassification.Hybrid.DriverBoth
import Maths.SixSpeciesClassification.Hybrid.DriverPrefix208

/-! The exact retained suffix for point 208. The prefix and its
refutation are bound to the same input by the kernel. -/
namespace Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Trace208
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem retained_checked :
    Core.sub (Driver.both WallDriven.label208 543019) late = true := by
  decide +kernel

theorem retained : Numeric.Retained (0x7a58a0410,0x580880010) 543019 late :=
  Driver.retained Driver.placed.2 Driver.complete.2 WallDriven.layouts.2.2 (by decide) retained_checked

theorem required (models : Core.Models (0x7a58a0410,0x580880010) early) :
    WallInput.Required (0x7a58a0410,0x580880010) :=
  Core.excludes retained impossible suffix_eq bounded models


set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``retained_checked, ``retained, ``required] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Trace208
