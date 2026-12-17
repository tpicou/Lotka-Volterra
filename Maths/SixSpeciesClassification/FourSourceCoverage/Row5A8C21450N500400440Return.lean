import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row5A8C21450N500400440

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x106003000000000,0xffff00f00000afaf0000ffff00af000000ff00000d0d0f0f0f0f0f0f20330030000000005551555555555555,0xffffffff00000000ffff0050ffff0000ff50ffffff00fffff0f2f0f0f0f0f0f0cdcccfcfffffffffaaaeaaaaaaaaaaaa⟩,
    ⟨0x116000000000000,0xffff00000000bfbf0000ffff00af000000ff00000d0d0f0f0f0f0f0f20330000000000005511555555555555,0xffffffff00000000ffff0000ffff0000ff50ffffff00fffff0f2f0f0f0f0f0f0cdcccfcfffffffffaaaeaaaaaaaaaaaa⟩,
    ⟨0x16000011000000,0xf0ff00000000bfbf0000ffff00af000000ff00000d0d0f0f0f0f0f0f20330000000000005511555555555555,0xffffffff01000f0fffff0000ffff0000ff50ffffff00fffff0f2f0f0f0f0f0f0cdcccfcfffffffffaaaeaaaaaaaaaaaa⟩,
    ⟨0x6003011000000,0xf0ff00f00000afaf0000ffff00af000000ff00000d0d0f0f0f0f0f0f20330030000000005551555555555555,0xffffffff01000f0fffff0050ffff0000ff50ffffff00fffff0f2f0f0f0f0f0f0cdcccfcfffffffffaaaeaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x5a8c21450 0x500400440 records
  (include_str "../../../research/six-species-classification/four-gain/5a8c21450-500400440/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/5a8c21450-500400440/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/5a8c21450-500400440/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row5A8C21450N500400440
