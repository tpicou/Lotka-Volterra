import Maths.SixSpeciesClassification.Hybrid.PositiveReduction
import Maths.SixSpeciesClassification.Hybrid.TemplateAssembly
import Maths.SixSpeciesClassification.Hybrid.ForestRemainder

/-! What is left of the positive direction after the checked reductions.
The 38 five-species checks also occur in the strong six-species cover.
The other template hypothesis has 512 members. The pilot is proved.
No assertion of permanence is inferred solely from a count. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage

/-- There are 1,469 point keys after applying 505 optional assignments,
248 cohort proofs and eight forest proofs. -/
theorem criterion_of_checks_and_keys
    (five : Assembly.Checked fiveIndices)
    (other : Assembly.Checked Assembly.otherIndices)
    (points : ∀ k ∈ Extra.remainingKeys, Points.PermanentKey k) :
    CriterionSuffices :=
  criterion_of_certificates (reducible_of_selected five)
    (Assembly.required five other) (Extra.required_iff_remaining_keys.mpr points)

/-- Equivalently, verify the extra 557 exact keys and handle the two
remaining groups of sizes 432 and 480 separately. -/
theorem criterion_of_groups
    (five : Assembly.Checked fiveIndices)
    (other : Assembly.Checked Assembly.otherIndices)
    (additional : Extra.Resolves Extra.splitRows)
    (cohort : ∀ k ∈ Points.cohortRemainder, Points.PermanentKey k)
    (outside : ∀ k ∈ Extra.outsideAfterForest, Points.PermanentKey k) :
    CriterionSuffices :=
  criterion_of_certificates (reducible_of_selected five)
    (Assembly.required five other)
    (Extra.required_iff_split_and_forest.mpr ⟨additional,cohort,outside⟩)

open Lean Elab Command in
run_cmd do
  for decl in #[``criterion_of_checks_and_keys, ``criterion_of_groups] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage
