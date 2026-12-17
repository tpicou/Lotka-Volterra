import Maths.SixSpeciesClassification.Hybrid.FiveReduction
import Maths.SixSpeciesClassification.Hybrid.ResidualVerified
import Maths.SixSpeciesClassification.Hybrid.CoverageSynthesis

/-! Two families of obligations for the positive direction. Neither
the order of the support enumeration nor a census total is a premise. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage

theorem criterion_of_templates_and_residual
    (templates : Templates.Required) (remaining : Points.ResidualRequired) :
    CriterionSuffices :=
  criterion_of_certificates (reducible_of_templates templates) templates
    (Points.required_of_residual remaining)

theorem criterion_of_templates_and_remaining
    (templates : Templates.Required)
    (remaining : ∀ k ∈ Points.afterVerified, Points.PermanentKey k) :
    CriterionSuffices :=
  criterion_of_certificates (reducible_of_templates templates) templates
    (Points.required_iff_after_verified.mpr remaining)

open Lean Elab Command in
run_cmd do
  for decl in #[``criterion_of_templates_and_residual, ``criterion_of_templates_and_remaining] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage
