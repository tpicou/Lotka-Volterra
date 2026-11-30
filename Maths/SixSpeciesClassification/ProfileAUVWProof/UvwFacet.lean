import Maths.SixSpeciesClassification.ProfileAUVWCheckedCNF

namespace Maths.SixSpeciesClassification.ProfileAUVWFinite
set_option maxRecDepth 100000
set_option maxHeartbeats 0

uvw_refutation uvw_facet (.uvw) (.facet)
  (include_str "../../../research/six-species-classification/continuation/profile-a-uvw-localization-2026-11-29/certificates/uvw-facet.cnf")
  (include_str "../../../research/six-species-classification/continuation/profile-a-uvw-localization-2026-11-29/certificates/uvw-facet.lrat")
  (include_str "../../../research/six-species-classification/continuation/profile-a-uvw-localization-2026-11-29/certificates/uvw-facet.rules")

end Maths.SixSpeciesClassification.ProfileAUVWFinite
