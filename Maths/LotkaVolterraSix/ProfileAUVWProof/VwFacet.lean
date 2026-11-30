import Maths.LotkaVolterraSix.ProfileAUVWCheckedCNF

namespace Maths.LotkaVolterraSix.ProfileAUVWFinite
set_option maxRecDepth 100000
set_option maxHeartbeats 0

uvw_refutation vw_facet (.vw) (.facet)
  (include_str "../../../research/lotka-volterra-six/continuation/profile-a-uvw-localization-2026-11-29/certificates/vw-facet.cnf")
  (include_str "../../../research/lotka-volterra-six/continuation/profile-a-uvw-localization-2026-11-29/certificates/vw-facet.lrat")
  (include_str "../../../research/lotka-volterra-six/continuation/profile-a-uvw-localization-2026-11-29/certificates/vw-facet.rules")

end Maths.LotkaVolterraSix.ProfileAUVWFinite
