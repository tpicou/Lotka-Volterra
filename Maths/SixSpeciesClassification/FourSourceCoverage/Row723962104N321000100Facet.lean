import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row723962104N321000100

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x723962104 0x321000100) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x723962104 0x321000100
  (include_str "../../../research/six-species-classification/four-gain/723962104-321000100/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/723962104-321000100/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/723962104-321000100/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row723962104N321000100
