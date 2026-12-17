import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row56AC62420N442422000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x56ac62420 0x442422000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x56ac62420 0x442422000
  (include_str "../../../research/six-species-classification/four-gain/56ac62420-442422000/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/56ac62420-442422000/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/56ac62420-442422000/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row56AC62420N442422000
