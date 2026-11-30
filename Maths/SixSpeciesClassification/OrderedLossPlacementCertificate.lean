import Maths.SixSpeciesClassification.OrderedLossAtlas

namespace Maths.SixSpeciesClassification.OrderedLossFinite
open ProfileAUVWClauses

set_option maxHeartbeats 0
set_option maxRecDepth 100000

family_order_refutation placement OrderedLossAtlas.config (.root)
  (include_str "../../research/six-species-classification/ordered-family/certificates/placement.cnf")
  (include_str "../../research/six-species-classification/ordered-family/certificates/placement.lrat")
  (include_str "../../research/six-species-classification/ordered-family/certificates/placement.rules")

end Maths.SixSpeciesClassification.OrderedLossFinite
