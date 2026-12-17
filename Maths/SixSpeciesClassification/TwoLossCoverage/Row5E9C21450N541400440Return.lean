import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row5E9C21450N541400440

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x106003000000000,0xf5ff00f00000afaf0000ffff00a7000000ff00000d0d0f0f0f0f0f0f20330030000000004051555500005555,0xffffffff00000000ffff0050ffff0000ff50ffffff00fffff0f2f0f0f0f0f0f0cdcccfcfffffffffaaaeaaaaaaaaaaaa⟩,
    ⟨0x116000000000000,0xf5ff00000000bfbf0000ffff00a7000000ff00000d0d0f0f0f0f0f0f20330000000000004011555500005555,0xffffffff00000000ffff0000ffff0000ff50ffffff00fffff0f2f0f0f0f0f0f0cdcccfcfffffffffaaaeaaaaaaaaaaaa⟩,
    ⟨0x16000011000000,0xf0ff00000000bfbf0000ffff00a7000000ff00000d0d0f0f0f0f0f0f20330000000000004011555500005555,0xffffffff01000f0fffff0000ffff0000ff50ffffff00fffff0f2f0f0f0f0f0f0cdcccfcfffffffffaaaeaaaaaaaaaaaa⟩,
    ⟨0x6003011000000,0xf0ff00f00000afaf0000ffff00a7000000ff00000d0d0f0f0f0f0f0f20330030000000004051555500005555,0xffffffff01000f0fffff0050ffff0000ff50ffffff00fffff0f2f0f0f0f0f0f0cdcccfcfffffffffaaaeaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x5e9c21450 0x541400440 records
  (include_str "../../../research/six-species-classification/two-loss/5e9c21450-541400440/cover.cnf")
  (include_str "../../../research/six-species-classification/two-loss/5e9c21450-541400440/cover.lrat")
  (include_str "../../../research/six-species-classification/two-loss/5e9c21450-541400440/cover.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row5E9C21450N541400440
