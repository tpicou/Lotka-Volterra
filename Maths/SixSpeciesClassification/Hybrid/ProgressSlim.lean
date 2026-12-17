import Maths.SixSpeciesClassification.Hybrid.ProgressTemplates
import Maths.SixSpeciesClassification.Hybrid.YieldSlimLink

namespace Maths.SixSpeciesClassification.Hybrid.Coverage.ProgressSlim
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem template_count : YieldSlimLink.otherLeft.length = 418 :=
  YieldSlimLink.other_count

/-- The complete point theorem is already included in the preceding reduction. -/
theorem classification_of_templates
    (other : Assembly.Checked YieldSlimLink.otherLeft) : Classification :=
  ProgressTemplates.classification_of_templates (YieldSlimLink.extend_other other)

open Lean Elab Command in
run_cmd do
  for decl in #[``template_count, ``classification_of_templates] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.ProgressSlim
