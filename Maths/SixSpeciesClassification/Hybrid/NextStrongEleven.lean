import Maths.SixSpeciesClassification.Hybrid.FirstStrongSix
import Maths.SixSpeciesClassification.Hybrid.Template63
import Maths.SixSpeciesClassification.Hybrid.Template46
import Maths.SixSpeciesClassification.Hybrid.Template61
import Maths.SixSpeciesClassification.Hybrid.Template0
import Maths.SixSpeciesClassification.Hybrid.Template6
import Maths.SixSpeciesClassification.Hybrid.Template28
import Maths.SixSpeciesClassification.Hybrid.Template9
import Maths.SixSpeciesClassification.Hybrid.Template25
import Maths.SixSpeciesClassification.Hybrid.Template15
import Maths.SixSpeciesClassification.Hybrid.Template650
import Maths.SixSpeciesClassification.Hybrid.Template51

namespace Maths.SixSpeciesClassification.Hybrid.Coverage.NextStrongEleven
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- The next eleven entries of the remaining ordered list. -/
def leading : List (Fin 551) := [8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19]
def otherLeft := FirstStrongSix.otherLeft.drop 11

theorem prefix_count : leading.length = 11 ∧ leading.Nodup := by decide +kernel

theorem other_count : otherLeft.length = 495 := by decide +kernel

theorem split_table : FirstStrongSix.otherLeft = leading ++ otherLeft := by decide +kernel

theorem proved : Assembly.Checked leading :=
  Assembly.add (j := 8) Template63.cycles Template63.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 9) Template46.cycles Template46.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 10) Template61.cycles Template61.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 11) Template0.cycles Template0.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 13) Template6.cycles Template6.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 14) Template28.cycles Template28.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 15) Template9.cycles Template9.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 16) Template25.cycles Template25.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 17) Template15.cycles Template15.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 18) Template650.cycles Template650.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 19) Template51.cycles Template51.weak_refuted (by decide +kernel) <|
  Assembly.empty

theorem extend_other (rest : Assembly.Checked otherLeft) :
    Assembly.Checked FirstStrongSix.otherLeft := by
  rw [split_table]
  exact Assembly.join proved rest

theorem checked_iff : Assembly.Checked FirstStrongSix.otherLeft ↔ Assembly.Checked otherLeft := by
  refine ⟨?_, extend_other⟩
  rw [split_table]
  exact fun all j hj => all j (List.mem_append.mpr (.inr hj))

open Lean Elab Command in
run_cmd do
  for decl in #[``prefix_count, ``other_count, ``split_table, ``proved, ``extend_other, ``checked_iff] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.NextStrongEleven
