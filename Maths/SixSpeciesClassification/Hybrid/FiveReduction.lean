import Maths.SixSpeciesClassification.Hybrid.FiveAssignments
import Maths.SixSpeciesClassification.Hybrid.SmallComponents
import Maths.SixSpeciesClassification.Hybrid.CoverageTemplates

/-! The remaining reducible systems are covered by the following sublist of
the optional checks for the strong case. The list equality checks each
pair of sign masks against the actual template table. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def fiveIndices : List (Fin 551) :=
  [5, 12, 24, 28, 32, 57, 66, 72, 83, 86, 88, 89, 95, 118, 127, 128, 131, 198, 204, 207, 209, 213, 216, 217, 218, 224, 225, 271, 273, 305, 308, 322, 338, 342, 374, 386, 394, 397]

theorem five_index_check :
    fiveIndices.length = 38 ∧ fiveIndices.Nodup ∧
    Five.hosts = fiveIndices.map Templates.template := by
  decide +kernel

theorem reducible_of_selected
    (selected : ∀ j ∈ fiveIndices, Templates.HasProof (Templates.template j)) :
    ReducibleSuffices := by
  apply Four.reducible_of_five
  apply Five.five_of_checks
  intro h member
  rw [five_index_check.2.2] at member
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp member
  exact selected j hj

theorem reducible_of_templates (templates : Templates.Required) : ReducibleSuffices :=
  reducible_of_selected fun j _ => templates j

theorem criterion_of_templates_and_strong (templates : Templates.Required)
    (strong : StrongSuffices) : CriterionSuffices :=
  suffices_iff.mpr ⟨reducible_of_templates templates,strong⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``five_index_check, ``reducible_of_selected, ``reducible_of_templates,
      ``criterion_of_templates_and_strong] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage
