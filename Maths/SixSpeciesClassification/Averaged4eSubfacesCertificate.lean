import Maths.SixSpeciesClassification.Averaged4eCheckedCNF

namespace Maths.SixSpeciesClassification.Averaged4eFinite
open ProfileAUVWClauses

set_option maxRecDepth 100000
set_option maxHeartbeats 0

averaged_refutation subfaces (.subfaces)
  (include_str "../../research/six-species-classification/averaged-base/certificates/subfaces.cnf")
  (include_str "../../research/six-species-classification/averaged-base/certificates/subfaces.lrat")
  (include_str "../../research/six-species-classification/averaged-base/certificates/subfaces.rules")
end Maths.SixSpeciesClassification.Averaged4eFinite
