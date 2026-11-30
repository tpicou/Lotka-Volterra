import Maths.SixSpeciesClassification.ProfileAUVWSignData
import Maths.SixSpeciesClassification.ProfileAUVWExpansion

namespace Maths.SixSpeciesClassification.ProfileAUVWSignTable
open ProfileAUVWRealization ProfileAUVWMixtures ProfileAUVWExpansion ProfileAUVWPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem vw_coeff (t : Mask) : ∀ i, resident t i = false → ∀ c : Fin 12,
    coeffSign .vw t i c = classify (fast .vw t i c) := by
  fin_cases t <;> decide +kernel

theorem vw_diff (p : Fin 6) : ∀ c : Fin 12, diffSign .vw p c =
    classify (add (fast .vw (comparison p).1 (comparison p).2.2 c)
      (mulTerm ([], -1) (fast .vw (comparison p).2.1 (comparison p).2.2 c))) := by
  fin_cases p <;> decide +kernel

end Maths.SixSpeciesClassification.ProfileAUVWSignTable
