import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row7218A2410N500880010

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x104005000220000,0xf5f5f0f00000cfcf0000ffff00f500f0000000000f030f0f0f0f0f0f22333333333333334505000055550000,0xffffffff0002000fffff0010ffff0000ff02ff0ffffffffff0f4f0f0f0f0f0f0cdccccccccccccccaabaffffaaaaffff⟩,
    ⟨0x106005000000000,0xfffff0f00000cfcf0000ffff00f500f0000000000f030f0f0f0f0f0f22333333333333334505000055550000,0xffffffff00000000ffff0010ffff0000ff02ff0ffffffffff0f4f0f0f0f0f0f0cdccccccccccccccaabaffffaaaaffff⟩,
    ⟨0x114000000220000,0xf5f500000000ffff0000ffff00f50000000000000f030f0f0f0f0f0f22333333333333334505000055550000,0xffffffff0002000fffff0000ffff0000ff02ff0ffffffffff0f4f0f0f0f0f0f0cdccccccccccccccaabaffffaaaaffff⟩,
    ⟨0x116000000000000,0xffff00000000ffff0000ffff00f50000000000000f030f0f0f0f0f0f22333333333333334505000055550000,0xffffffff00000000ffff0000ffff0000ff02ff0ffffffffff0f4f0f0f0f0f0f0cdccccccccccccccaabaffffaaaaffff⟩ ]

condensed_return_refutation covered 0x7218a2410 0x500880010 records
  (include_str "../../../research/six-species-classification/four-gain/7218a2410-500880010/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/7218a2410-500880010/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/7218a2410-500880010/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row7218A2410N500880010
