import Maths.SixSpeciesClassification.ProfileAUVWProof.UwSigns
import Maths.SixSpeciesClassification.ProfileAUVWProof.VwSigns
import Maths.SixSpeciesClassification.ProfileAUVWProof.UvwSigns

import Maths.SixSpeciesClassification.ProfileAUVWProof.WSigns
import Maths.SixSpeciesClassification.ProfileAUVWProof.USigns
import Maths.SixSpeciesClassification.ProfileAUVWProof.VSigns
import Maths.SixSpeciesClassification.ProfileAUVWProof.UvSigns

namespace Maths.SixSpeciesClassification.ProfileAUVWSignTable
open ProfileAUVWSignedBasis ProfileAUVWPolynomial ProfileAUVWMixtures ProfileAUVWRealization
open ProfileAUVWExpansion

theorem coeff_checked (k : Relative) (t : Mask) (i : Fin 6) (missing : resident t i = false)
    (c : Fin 12) : coeffSign k t i c = classify (coefficient k t i c.val) := by
  rw [← fast_eq k t i c]
  cases k with
  | uw => exact uw_coeff t i missing c
  | vw => exact vw_coeff t i missing c
  | uvw => exact uvw_coeff t i missing c
  | w => exact w_coeff t i missing c
  | u => exact u_coeff t i missing c
  | v => exact v_coeff t i missing c
  | uv => exact uv_coeff t i missing c

theorem diff_checked (k : Relative) (p : Fin 6) (c : Fin 12) :
    diffSign k p c = classify (difference k (comparison p).1 (comparison p).2.1
      (comparison p).2.2 c.val) := by
  simp only [difference,← fast_eq k _ _ c]
  cases k with
  | uw => exact uw_diff p c
  | vw => exact vw_diff p c
  | uvw => exact uvw_diff p c
  | w => exact w_diff p c
  | u => exact u_diff p c
  | v => exact v_diff p c
  | uv => exact uv_diff p c

end Maths.SixSpeciesClassification.ProfileAUVWSignTable
