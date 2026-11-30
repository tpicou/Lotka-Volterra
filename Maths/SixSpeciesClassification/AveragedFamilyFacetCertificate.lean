import Maths.SixSpeciesClassification.AveragedFamilyClauses

namespace Maths.SixSpeciesClassification.AveragedFamilyFinite
open ProfileAUVWClauses

set_option maxRecDepth 100000
set_option maxHeartbeats 0

averaged_family_refutation facet (.facet)
  (include_str "../../research/six-species-classification/averaged-family/certificates/facet.cnf")
  (include_str "../../research/six-species-classification/averaged-family/certificates/facet.lrat")
  (include_str "../../research/six-species-classification/averaged-family/certificates/facet.rules")
end Maths.SixSpeciesClassification.AveragedFamilyFinite
