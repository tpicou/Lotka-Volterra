import Maths.SixSpeciesClassification.ProfileAUVWSignData
import Maths.SixSpeciesClassification.ProfileAUVWExpansion

namespace Maths.SixSpeciesClassification.ProfileAUVWSignTable
open ProfileAUVWRealization ProfileAUVWMixtures ProfileAUVWExpansion ProfileAUVWPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem v_coeff (t : Mask) : ∀ i, resident t i = false → ∀ c : Fin 12,
    coeffSign .v t i c = classify (fast .v t i c) := by
  fin_cases t <;> decide +kernel

theorem v_diff (p : Fin 6) : ∀ c : Fin 12, diffSign .v p c =
    classify (add (fast .v (comparison p).1 (comparison p).2.2 c)
      (mulTerm ([], -1) (fast .v (comparison p).2.1 (comparison p).2.2 c))) := by
  fin_cases p <;> decide +kernel

end Maths.SixSpeciesClassification.ProfileAUVWSignTable
