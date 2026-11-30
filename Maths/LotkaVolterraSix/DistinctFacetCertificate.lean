import Maths.LotkaVolterraSix.DistinctClauses

namespace Maths.LotkaVolterraSix.DistinctFinite
open ProfileAUVWClauses

set_option maxRecDepth 100000
set_option maxHeartbeats 0

distinct_family_refutation facet (.facet)
  (include_str "../../research/six-species-classification/distinct-family/certificates/facet.cnf")
  (include_str "../../research/six-species-classification/distinct-family/certificates/facet.lrat")
  (include_str "../../research/six-species-classification/distinct-family/certificates/facet.rules")
end Maths.LotkaVolterraSix.DistinctFinite
