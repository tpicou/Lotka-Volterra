import Maths.SixSpeciesClassification.CondensedReturnPaths
import Maths.SixSpeciesClassification.CondensedTemplateData

/-! Kernel checks tying every propagated record to a verified grouping and
every resulting ring to one of the twelve templates. -/
namespace Maths.SixSpeciesClassification
open Maths.Counterexample

namespace CondensedReturns
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem grouping_checked : groupCheck entries groups rings = true := by decide +kernel

theorem ecological_of_templates (bounds : ∀ t ∈ templates, t.Bound)
    (A : Interaction) (member : CondensedCatalogue.Member A) : EcologicalPermanence A :=
  ecological_of_rings CondensedCatalogue.verified inventory.1 for_row
    (fun _ he σ _ hd => envelope_eq_scope he σ hd)
    grouping_checked (templates_provide bounds) A member

end CondensedReturns
end Maths.SixSpeciesClassification
