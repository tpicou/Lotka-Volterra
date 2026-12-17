import Maths.SixSpeciesClassification.Hybrid.TemplateAssembly
import Maths.SixSpeciesClassification.Hybrid.Template584
import Maths.SixSpeciesClassification.Hybrid.Template58
import Maths.SixSpeciesClassification.Hybrid.Template624
import Maths.SixSpeciesClassification.Hybrid.Template35
import Maths.SixSpeciesClassification.Hybrid.Template53
import Maths.SixSpeciesClassification.Hybrid.Template49

/-! The first six entries remaining after the pilot and the 38 shared templates. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.FirstStrongSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def leading : List (Fin 551) := [1, 2, 3, 4, 6, 7]
def otherLeft := Assembly.otherIndices.drop 6

theorem prefix_count : leading.length = 6 ∧ leading.Nodup := by decide +kernel

theorem other_count : otherLeft.length = 506 := by decide +kernel

theorem split_table : Assembly.otherIndices = leading ++ otherLeft := by decide +kernel

theorem proved : Assembly.Checked leading :=
  Assembly.add (j := 1) Template584.cycles Template584.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 2) Template58.cycles Template58.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 3) Template624.cycles Template624.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 4) Template35.cycles Template35.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 6) Template53.cycles Template53.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 7) Template49.cycles Template49.weak_refuted (by decide +kernel) <|
  Assembly.empty

theorem extend_other (rest : Assembly.Checked otherLeft) :
    Assembly.Checked Assembly.otherIndices := by
  rw [split_table]
  exact Assembly.join proved rest

theorem checked_iff : Assembly.Checked Assembly.otherIndices ↔ Assembly.Checked otherLeft := by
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

end Maths.SixSpeciesClassification.Hybrid.Coverage.FirstStrongSix
