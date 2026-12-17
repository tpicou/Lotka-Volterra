import Maths.SixSpeciesClassification.Hybrid.CoverageAll
import Maths.SixSpeciesClassification.Hybrid.CoverageReject
import Maths.SixSpeciesClassification.Hybrid.CoveragePointRows
import Maths.SixSpeciesClassification.Hybrid.CoverageTemplateRows

/-! Combine the finite exhaustive cover with the two families of
mathematical obligations. No supplied hypothesis concerns counts, sign
placements, support coverage or correctness of a census program. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage

theorem strong_of_certificates (optional : Templates.Required) (exactKeys : Points.Required) :
    StrongSuffices := by
  intro b hb
  obtain ⟨i,lo,hi,hit⟩ := Reject.positive_rows All.exhaustive b hb
  by_cases small : i < 2765
  · exact Templates.template_rows optional i lo small b hb hit
  · exact Points.point_rows exactKeys i (le_of_not_gt small) hi b hb hit

theorem criterion_of_certificates (cuts : ReducibleSuffices)
    (optional : Templates.Required) (exactKeys : Points.Required) : CriterionSuffices :=
  suffices_iff.mpr ⟨cuts,strong_of_certificates optional exactKeys⟩

open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  for decl in #[``strong_of_certificates,``criterion_of_certificates] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage
