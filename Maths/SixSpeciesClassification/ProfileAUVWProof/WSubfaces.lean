import Maths.SixSpeciesClassification.ProfileAUVWCheckedCNF

namespace Maths.SixSpeciesClassification.ProfileAUVWFinite
set_option maxRecDepth 100000
set_option maxHeartbeats 0

uvw_refutation w_subfaces (.w) (.subfaces)
  (include_str "../../../research/six-species-classification/continuation/profile-a-uvw-localization-2026-11-29/certificates/w-subfaces.cnf")
  (include_str "../../../research/six-species-classification/continuation/profile-a-uvw-localization-2026-11-29/certificates/w-subfaces.lrat")
  (include_str "../../../research/six-species-classification/continuation/profile-a-uvw-localization-2026-11-29/certificates/w-subfaces.rules")

end Maths.SixSpeciesClassification.ProfileAUVWFinite
