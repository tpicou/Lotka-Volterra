import Maths.LotkaVolterraSix.Averaged4eCheckedCNF

namespace Maths.LotkaVolterraSix.Averaged4eFinite
open ProfileAUVWClauses

set_option maxRecDepth 100000
set_option maxHeartbeats 0

averaged_refutation root (.root)
  (include_str "../../research/six-species-classification/averaged-base/certificates/placement.cnf")
  (include_str "../../research/six-species-classification/averaged-base/certificates/placement.lrat")
  (include_str "../../research/six-species-classification/averaged-base/certificates/placement.rules")
end Maths.LotkaVolterraSix.Averaged4eFinite
