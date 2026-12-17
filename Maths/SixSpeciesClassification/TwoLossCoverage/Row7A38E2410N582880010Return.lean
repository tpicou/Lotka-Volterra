import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row7A38E2410N582880010

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x104005000220000,0xf5f5f0f00000c3cf0000ffff00f500f0000000000f030f0f0f0f0f0f20133033000033334105000000550000,0xffffffff0002000fffff0010ffff0000ff02ff0ffffffffff0f4f0f0f0f0f0f0cdccccccccccccccaabaafffaaaaffff⟩,
    ⟨0x106005000000000,0xfffff0f00000c3cf0000ffff00f500f0000000000f030f0f0f0f0f0f20133033000033334105000000550000,0xffffffff00000000ffff0010ffff0000ff02ff0ffffffffff0f4f0f0f0f0f0f0cdccccccccccccccaabaafffaaaaffff⟩,
    ⟨0x114000000220000,0xf5f500000000d3ff0000ffff00f50000000000000f030f0f0f0f0f0f20133033000033334105000000550000,0xffffffff0002000fffff0000ffff0000ff02ff0ffffffffff0f4f0f0f0f0f0f0cdccccccccccccccaabaafffaaaaffff⟩,
    ⟨0x116000000000000,0xffff00000000d3ff0000ffff00f50000000000000f030f0f0f0f0f0f20133033000033334105000000550000,0xffffffff00000000ffff0000ffff0000ff02ff0ffffffffff0f4f0f0f0f0f0f0cdccccccccccccccaabaafffaaaaffff⟩ ]

condensed_return_refutation covered 0x7a38e2410 0x582880010 records
  (include_str "../../../research/six-species-classification/two-loss/7a38e2410-582880010/cover.cnf")
  (include_str "../../../research/six-species-classification/two-loss/7a38e2410-582880010/cover.lrat")
  (include_str "../../../research/six-species-classification/two-loss/7a38e2410-582880010/cover.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row7A38E2410N582880010
