import Maths.SixSpeciesClassification.ProfileAUVWSignData
import Maths.SixSpeciesClassification.ProfileAUVWExpansion

namespace Maths.SixSpeciesClassification.ProfileAUVWSignTable
open ProfileAUVWRealization ProfileAUVWMixtures ProfileAUVWExpansion ProfileAUVWPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem uw_coeff (t : Mask) : ∀ i, resident t i = false → ∀ c : Fin 12,
    coeffSign .uw t i c = classify (fast .uw t i c) := by
  fin_cases t <;> decide +kernel

theorem uw_diff (p : Fin 6) : ∀ c : Fin 12, diffSign .uw p c =
    classify (add (fast .uw (comparison p).1 (comparison p).2.2 c)
      (mulTerm ([], -1) (fast .uw (comparison p).2.1 (comparison p).2.2 c))) := by
  fin_cases p <;> decide +kernel

end Maths.SixSpeciesClassification.ProfileAUVWSignTable
