import Maths.SixSpeciesClassification.Hybrid.StrongEightLink
import Maths.SixSpeciesClassification.Hybrid.StrongNextEightSection

namespace Maths.SixSpeciesClassification.Hybrid.Coverage.StrongNextEightLink
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

open StrongNextEightSection (leading proved)

def otherLeft := StrongEightLink.otherLeft.drop 8

theorem other_count : otherLeft.length = 479 := by decide +kernel

theorem split_table : StrongEightLink.otherLeft = leading ++ otherLeft := by decide +kernel

theorem extend_other (rest : Assembly.Checked otherLeft) :
    Assembly.Checked StrongEightLink.otherLeft := by
  rw [split_table]
  exact Assembly.join proved rest

theorem checked_iff : Assembly.Checked StrongEightLink.otherLeft ↔ Assembly.Checked otherLeft := by
  refine ⟨?_, extend_other⟩
  rw [split_table]
  exact fun all j hj => all j (List.mem_append.mpr (.inr hj))

open Lean Elab Command in
run_cmd do
  for decl in #[``other_count, ``split_table, ``extend_other, ``checked_iff] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.StrongNextEightLink
