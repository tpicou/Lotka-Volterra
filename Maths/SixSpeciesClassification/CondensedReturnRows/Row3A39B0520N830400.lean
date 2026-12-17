import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row3A39B0520N830400

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x220440000c00000,0xbfbf55550000f3f30000ffff00bf0055000000000c0e0400000c000033031100003300005151000055550000,0xffffffff00400000ffff0400ffff0000ff40ff00fffffffff3f0f3f0f3f3ffffccecccfcccccffffaeaaffffaaaaffff⟩,
    ⟨0x260440000000000,0xffff55550000f3f30000ffff00bf0055000000000c0e04000000000033131100000000005151000055550000,0xffffffff00000000ffff0400ffff0000ff40ff00fffffffff3f0f3f0f3f3ffffccecccfcccccffffaeaaffffaaaaffff⟩,
    ⟨0x620000000c00000,0xbfbf00000000fff30000ffff00bf0000000000000c0e0000000c000033030000003300005151000055550000,0xffffffff00400000ffff0000ffff0000ff40ff00fffffffff3f0f3f0f3f3ffffccecccfcccccffffaeaaffffaaaaffff⟩,
    ⟨0x660000000000000,0xffff00000000fff30000ffff00bf0000000000000c0e00000000000033130000000000005151000055550000,0xffffffff00000000ffff0000ffff0000ff40ff00fffffffff3f0f3f0f3f3ffffccecccfcccccffffaeaaffffaaaaffff⟩ ]

condensed_return_refutation covered 0x3a39b0520 0x830400 records
  (include_str "../../../research/six-species-classification/condensed-returns/3a39b0520-830400/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/3a39b0520-830400/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/3a39b0520-830400/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row3A39B0520N830400
