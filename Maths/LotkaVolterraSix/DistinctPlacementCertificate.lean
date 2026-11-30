import Maths.LotkaVolterraSix.DistinctClauses

namespace Maths.LotkaVolterraSix.DistinctFinite
open ProfileAUVWClauses

set_option maxRecDepth 100000
set_option maxHeartbeats 0

distinct_family_refutation root (.root)
  (include_str "../../research/six-species-classification/distinct-family/certificates/placement.cnf")
  (include_str "../../research/six-species-classification/distinct-family/certificates/placement.lrat")
  (include_str "../../research/six-species-classification/distinct-family/certificates/placement.rules")
end Maths.LotkaVolterraSix.DistinctFinite
