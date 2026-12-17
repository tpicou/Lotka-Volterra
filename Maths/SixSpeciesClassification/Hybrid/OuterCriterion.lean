import Maths.SixSpeciesClassification.Hybrid.Outer66
import Maths.SixSpeciesClassification.Hybrid.WallGroups

/-! A conditional application to the locked sufficiency target. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem criterion_of_outer_groups
    (five : Assembly.Checked fiveIndices.tail)
    (other : Assembly.Checked Assembly.otherIndices)
    (additional : Extra.Resolves Extra.splitRows)
    (cohort : ∀ k ∈ Points.cohortRemainder, Points.PermanentKey k)
    (panel : WallPanel.Required)
    (adaptive : Extra.Resolves Extra.adaptiveRows)
    (portfolio : WallInput.Required (Portfolio2028.arcs,Portfolio2028.negatives))
    (outer : Outer66.Required)
    (remaining : Extra.Resolves Outer66.remaining) :
    CriterionSuffices :=
  criterion_of_wall_groups five other additional cohort panel adaptive portfolio
    ((Outer66.remaining_iff outer).mpr remaining)

open Lean Elab Command in
run_cmd do
  let decl := ``criterion_of_outer_groups
  let axs ← Lean.collectAxioms decl
  for ax in axs do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
  logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage
