import Maths.SixSpeciesClassification.Hybrid.Extra194
import Maths.SixSpeciesClassification.Hybrid.Progress194
import Maths.SixSpeciesClassification.Hybrid.YieldTwinLink

namespace Maths.SixSpeciesClassification.Hybrid.Coverage.ProgressTemplates
open Maths.Counterexample
open CondensedFacetTransport (Realizes)

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem pending_eq : Progress194.pending = Extra194.keys := by
  decide +kernel

theorem pending_resolved : ∀ k ∈ Progress194.pending, Points.PermanentKey k := by
  rw [pending_eq]
  exact Extra194.resolved

theorem points_required : Points.Required :=
  Progress194.required_iff_pending.mpr pending_resolved

/-- Every realization of any of the 2230 point representatives, up to relabeling. -/
theorem all_points_end_to_end (A : Interaction)
    (member : ∃ j : Fin 2230, ∃ σ,
      Realizes (Points.representative j).1 (Points.representative j).2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨j,σ,signs⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (points_required j _ signs)

theorem template_count : YieldTwinLink.otherLeft.length = 424 :=
  YieldTwinLink.other_count

/-- Only the specified template list remains as a hypothesis. -/
theorem classification_of_templates
    (other : Assembly.Checked YieldTwinLink.otherLeft) : Classification :=
  Progress194.classification_of_pending (YieldTwinLink.extend_other other) pending_resolved

open Lean Elab Command in
run_cmd do
  for decl in #[``pending_eq, ``pending_resolved, ``points_required, ``all_points_end_to_end, ``template_count, ``classification_of_templates] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.ProgressTemplates
