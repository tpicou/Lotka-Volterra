import Maths.SixSpeciesClassification.BulkAveraged4eSelected
import Maths.SixSpeciesClassification.BulkAveraged4eOrdinary
import Maths.SixSpeciesClassification.BulkAveraged4eSource53

/-! Actual-matrix exclusion for the two averaged4e source pools, including
zero optional coefficients and zero weights on optional selected faces.
The endpoints use original individual face masses.  They do not assert the
external scanner, canonical class bindings, or residual SMT classification. -/

namespace Maths.SixSpeciesClassification.BulkAveraged4e

theorem source53_all_exclusion (p : Parameters) (hp : Positive p)
    (v : Mixture p 53) : False := by
  by_cases hz : v.source.weights.u = 0
  · exact ordinary_exclusion p hp (v.without53 hz)
  · exact source53_exclusion p hp v
      (lt_of_le_of_ne v.source.weights.hu (Ne.symm hz))

/-- Source37/39/45 and terminal28/29/60 with original nonnegative face masses. -/
theorem selected_ordinary_exclusion (p : Parameters) (hp : Positive p)
    (v : SelectedMixture p 45) : False :=
  ordinary_exclusion p hp v.normalize

/-- Source37/39/53 and terminal28/29/60 with original nonnegative face masses. -/
theorem selected_source53_exclusion (p : Parameters) (hp : Positive p)
    (v : SelectedMixture p 53) : False :=
  source53_all_exclusion p hp v.normalize

end Maths.SixSpeciesClassification.BulkAveraged4e
