import Maths.SixSpeciesClassification.ProfileAUVWCheckedCNF

namespace Maths.SixSpeciesClassification.ProfileAUVWFinite
set_option maxRecDepth 100000
set_option maxHeartbeats 0

uvw_refutation uvw_root (.uvw) (.root)
  (include_str "../../../research/six-species-classification/continuation/profile-a-uvw-localization-2026-11-29/certificates/uvw-root.cnf")
  (include_str "../../../research/six-species-classification/continuation/profile-a-uvw-localization-2026-11-29/certificates/uvw-root.lrat")
  (include_str "../../../research/six-species-classification/continuation/profile-a-uvw-localization-2026-11-29/certificates/uvw-root.rules")

end Maths.SixSpeciesClassification.ProfileAUVWFinite
