import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.RingRows.Row76990A310N21900100

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x1040000020800000,0xdfffffff0000bfff0000aaaa00f00000002000000f0f000f0f0f0f0f20300030303030305000555555555555,0xffffffff20000000ffff0000ffff0000ff00ff00ffcfffcff0f0f0f0f0f0f0f0dfcfcfcfcfcfcfcfaaffaaaaaaaaaaaa⟩,
    ⟨0x240030020800000,0xdfffffff0000aaff0000aaaa00f300f3002000000a0f000f0f0f0f0f20300030303030304100555555555555,0xffffffff20000000ffff0100ffff5555ff00ff00ffcfffcff0f0f3f0f0f0f0f0cfcfffcfcfcfcfcfaaffaaaaaaaaaaaa⟩,
    ⟨0x340000020800000,0xdfffffff0000bfff0000aaaa00f30000002000000a0f000f0f0f0f0f20300030303030304100555555555555,0xffffffff20000000ffff0000ffff0000ff00ff00ffcfffcff1f0f0f0f0f0f0f0dfcfcfcfcfcfcfcfaaffaaaaaaaaaaaa⟩,
    ⟨0x40300020800000,0xdfffffff0000aaff0000aaaa00f000f0002000000a0f0f0f0f0f0f0f20300030303030305000555555555555,0xffffffff20000000ffff1000ffff5555ff00ff00ffcfffcff0f0f0f0f0f0f0f0cfcfffcfcfcfcfcfaaffaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x76990a310 0x21900100 records
  (include_str "../../../research/six-species-classification/ring-rows/76990a310-21900100/cover.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/76990a310-21900100/cover.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/76990a310-21900100/cover.rules")

end Maths.SixSpeciesClassification.RingRows.Row76990A310N21900100
