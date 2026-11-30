import Maths.SixSpeciesClassification.AveragedFamilyClauses

namespace Maths.SixSpeciesClassification.AveragedFamilyFinite
open ProfileAUVWClauses

set_option maxRecDepth 100000
set_option maxHeartbeats 0

averaged_family_refutation root (.root)
  (include_str "../../research/six-species-classification/averaged-family/certificates/placement.cnf")
  (include_str "../../research/six-species-classification/averaged-family/certificates/placement.lrat")
  (include_str "../../research/six-species-classification/averaged-family/certificates/placement.rules")
end Maths.SixSpeciesClassification.AveragedFamilyFinite
