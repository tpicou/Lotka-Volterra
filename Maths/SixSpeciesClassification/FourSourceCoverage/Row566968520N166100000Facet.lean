import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row566968520N166100000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x566968520 0x166100000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x566968520 0x166100000
  (include_str "../../../research/six-species-classification/four-gain/566968520-166100000/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/566968520-166100000/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/566968520-166100000/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row566968520N166100000
