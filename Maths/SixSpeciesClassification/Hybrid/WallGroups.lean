import Maths.SixSpeciesClassification.Hybrid.WallAssignments
import Maths.SixSpeciesClassification.Hybrid.WallInput
import Maths.SixSpeciesClassification.Hybrid.Portfolio2028
import Maths.SixSpeciesClassification.Hybrid.PositiveGroups
import Maths.SixSpeciesClassification.Hybrid.Template30

/-! Binding the two tests to the actual signed keys and criterion.
The algebraic obligations are over all real realizations, including
ties and arbitrary deletions of the optional entries. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage
open CondensedFacetTransport (signed)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Portfolio2028

theorem cycles : GraphDecision.cycleAccepts (signed arcs negatives) = true := by
  decide +kernel

theorem of_real_exclusion (exclude : WallInput.Required (arcs, negatives)) :
    TemplatePermanent := by
  intro a n sub
  exact WallInput.of_subpattern (k := (arcs,negatives)) sub cycles exclude

end Portfolio2028

theorem selected_tail_count : fiveIndices.tail.length = 37 := by decide +kernel

theorem selected_of_tail (tail : Assembly.Checked fiveIndices.tail) :
    Assembly.Checked fiveIndices :=
  Assembly.add (j := 5) Template30.cycles Template30.weak_refuted (by decide +kernel) tail

theorem criterion_of_wall_groups
    (five : Assembly.Checked fiveIndices.tail)
    (other : Assembly.Checked Assembly.otherIndices)
    (additional : Extra.Resolves Extra.splitRows)
    (cohort : ∀ k ∈ Points.cohortRemainder, Points.PermanentKey k)
    (panel : WallPanel.Required)
    (adaptive : Extra.Resolves Extra.adaptiveRows)
    (portfolio : WallInput.Required (Portfolio2028.arcs,Portfolio2028.negatives))
    (remaining : Extra.Resolves Portfolio2028.remaining) :
    CriterionSuffices := by
  apply criterion_of_groups (selected_of_tail five) other additional cohort
  exact (Portfolio2028.outside_iff_remaining
    (Portfolio2028.of_real_exclusion portfolio)).mpr
      ⟨WallPanel.determinant_resolved panel,adaptive,remaining⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``Portfolio2028.cycles,``Portfolio2028.of_real_exclusion,
      ``selected_tail_count,``selected_of_tail,``criterion_of_wall_groups] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage
