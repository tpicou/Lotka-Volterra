import Maths.SixSpeciesClassification.Hybrid.CoverageRefutation
import Maths.SixSpeciesClassification.Hybrid.CoverageRows

/-! The complete cover of all thirty ordered support bits. This module
checks exhaustiveness independently of the interpretation of each row.
The remaining proof obligation is ValidRow at every referenced index. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.All

set_option maxRecDepth 100000
set_option maxHeartbeats 0

coverage_refutation complete rows
  (include_str "../../../research/six-species-classification/ordered-coverage/coverage.cnf")
  (include_str "../../../research/six-species-classification/ordered-coverage/coverage.lrat")
  (include_str "../../../research/six-species-classification/ordered-coverage/coverage.rules")

/-- Every support belongs to an interval from the encoded list. -/
theorem exhaustive : Exhaustive rows := complete

theorem strong_of_valid (valid : ∀ i, i < rows.size → ValidRow (row rows i)) :
    StrongSuffices :=
  strong_of_rows rows exhaustive valid

theorem suffices_of_valid (cuts : ReducibleSuffices)
    (valid : ∀ i, i < rows.size → ValidRow (row rows i)) : CriterionSuffices :=
  criterion_of_rows cuts rows exhaustive valid

open Lean Elab Command in
run_cmd do
  for decl in #[``row_count,``exhaustive,``strong_of_valid,``suffices_of_valid] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.All
