import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row5EA520420N62420000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x5ea520420 0x62420000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x5ea520420 0x62420000
  (include_str "../../../research/six-species-classification/four-gain/5ea520420-62420000/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/5ea520420-62420000/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/5ea520420-62420000/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row5EA520420N62420000
