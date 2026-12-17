import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row7238A1208N321000200

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x7238a1208 0x321000200) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x7238a1208 0x321000200
  (include_str "../../../research/six-species-classification/four-gain/7238a1208-321000200/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/7238a1208-321000200/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/7238a1208-321000200/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row7238A1208N321000200
