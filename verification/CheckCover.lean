import Maths.SixSpeciesClassification.Hybrid.FinalTemplates
import Maths.SixSpeciesClassification.Hybrid.ProgressTemplates

/- Reassemble both directions without importing FinalAssembly or ProgressSlim.
   Only the two indexed certificate families are parameters of fromFamilies. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.CheckCover

open Maths.Counterexample
open CondensedFacetTransport (signed Realizes)
open All (rows)

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem everyRow (T : Templates.Required) (P : Points.Required)
    (i : ℕ) (hi : i < rows.size) : ValidRow (row rows i) := by
  rw [All.row_count] at hi
  by_cases excluded : i < 946
  · exact Reject.valid_of_rejected (Reject.rejected i excluded)
  by_cases upper : i < 2765
  · exact Templates.template_rows T i (le_of_not_gt excluded) upper
  · exact Points.point_rows P i (le_of_not_gt upper) hi

theorem fromFamilies (T : Templates.Required) (P : Points.Required) : Classification :=
  classification_of_obligations HKS.cycle_necessity obstruction_host_failure
    (criterion_of_rows (reducible_of_templates T) rows All.exhaustive (everyRow T P))

theorem templates : ∀ j : Fin 551,
    GraphDecision.cycleAccepts (signed (Templates.template j).1 (Templates.template j).2) = true ∧
    Optional.Refuted (Templates.template j).1 (Templates.template j).2 :=
  Assembly.required Assembly.selected_templates <|
  FirstStrongSix.extend_other <|
  NextStrongEleven.extend_other <|
  Progress194.templates_iff.mpr <|
  YieldTwinLink.extend_other <|
  YieldSlimLink.extend_other FinalTemplates.proved

theorem points : ∀ j : Fin 2230, ∀ B : Interaction,
    Realizes (Points.representative j).1 (Points.representative j).2 B →
    Maths.LotkaVolterra.QualitativelyPermanent B :=
  ProgressTemplates.points_required

theorem reconstructed (A : Interaction) (hn : ∀ i, A i i < 0) :
    EcologicalPermanence A ↔ Criterion (graph A hn) :=
  fromFamilies templates points A hn

open Lean Elab Command in
run_cmd do
  for decl in #[``everyRow, ``fromFamilies, ``templates, ``points, ``reconstructed] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.CheckCover
