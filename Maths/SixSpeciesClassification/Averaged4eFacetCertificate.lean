import Maths.SixSpeciesClassification.Averaged4eCheckedCNF

namespace Maths.SixSpeciesClassification.Averaged4eFinite
open ProfileAUVWClauses

set_option maxRecDepth 100000
set_option maxHeartbeats 0

averaged_refutation facet (.facet)
  (include_str "../../research/six-species-classification/averaged-base/certificates/facet.cnf")
  (include_str "../../research/six-species-classification/averaged-base/certificates/facet.lrat")
  (include_str "../../research/six-species-classification/averaged-base/certificates/facet.rules")
end Maths.SixSpeciesClassification.Averaged4eFinite
