import Maths.SixSpeciesClassification.ProfileAUVWCheckedCNF

namespace Maths.SixSpeciesClassification.ProfileAUVWFinite
set_option maxRecDepth 100000
set_option maxHeartbeats 0

uvw_refutation uv_facet (.uv) (.facet)
  (include_str "../../../research/six-species-classification/continuation/profile-a-uvw-localization-2026-11-29/certificates/uv-facet.cnf")
  (include_str "../../../research/six-species-classification/continuation/profile-a-uvw-localization-2026-11-29/certificates/uv-facet.lrat")
  (include_str "../../../research/six-species-classification/continuation/profile-a-uvw-localization-2026-11-29/certificates/uv-facet.rules")

end Maths.SixSpeciesClassification.ProfileAUVWFinite
