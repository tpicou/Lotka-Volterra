import Maths.SixSpeciesClassification.AveragedFamilyClauses

namespace Maths.SixSpeciesClassification.AveragedFamilyFinite
open ProfileAUVWClauses

set_option maxRecDepth 100000
set_option maxHeartbeats 0

averaged_family_refutation subfaces (.subfaces)
  (include_str "../../research/six-species-classification/averaged-family/certificates/subfaces.cnf")
  (include_str "../../research/six-species-classification/averaged-family/certificates/subfaces.lrat")
  (include_str "../../research/six-species-classification/averaged-family/certificates/subfaces.rules")
end Maths.SixSpeciesClassification.AveragedFamilyFinite
