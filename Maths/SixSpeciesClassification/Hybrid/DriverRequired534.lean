import Maths.SixSpeciesClassification.Hybrid.DriverBoth
import Maths.SixSpeciesClassification.Hybrid.DriverPrefix534

/-! The exact retained suffix for point 534. The prefix and its
refutation are bound to the same input by the kernel. -/
namespace Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Trace534
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem retained_checked :
    Core.sub (Driver.both WallDriven.label532 560257) late = true := by
  decide +kernel

theorem retained : Numeric.Retained (0x6a6950810,0x480850000) 560257 late :=
  Driver.retained Driver.placed.1 Driver.complete.1 WallDriven.layouts.2.1 (by decide) retained_checked

theorem required (models : Core.Models (0x6a6950810,0x480850000) early) :
    WallInput.Required (0x6a6950810,0x480850000) :=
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

end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Trace534
