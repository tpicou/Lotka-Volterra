import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row709C22918N100C00110

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1020000040800000,0xb0f0f0f00000f0f00000ffff00f00000005500000f0f000f0f0f0f0f30000000303030304050000055550000,0xffffffff45000000ffff0000ffff0000ff00ff00ffaafffff0f0f0f0f0f0f0f0cfffcfffcfcfcfcfbaaaffffaaaaffff⟩,
    ⟨0x1202000040800000,0xb2f3f3f30000f3f30000ffff00f30000005500000f0000000f0f0f0f30000000303030304151000055550000,0xffffffff45000000ffff0000ffff0000ff00ff00ffaafffff0f3f0f3f0f0f0f0cfffcfffcfcfcfcfbaaaffffaaaaffff⟩,
    ⟨0x202500040800000,0xb2f3f3f30000c3f30000ffff00f30051005500000f0005000f0f0f0f30001000303030304151000055550000,0xffffffff45000000ffff1000ffff0000ff00ff00ffaafffff0f3f0f3f0f0f0f0cfffcfffcfcfcfcfbaaaffffaaaaffff⟩,
    ⟨0x20500040800000,0xb0f0f0f00000c0f00000ffff00f00050005500000f0f050f0f0f0f0f30001000303030304050000055550000,0xffffffff45000000ffff1000ffff0000ff00ff00ffaafffff0f0f0f0f0f0f0f0cfffcfffcfcfcfcfbaaaffffaaaaffff⟩ ]

condensed_return_refutation covered 0x709c22918 0x100c00110 records
  (include_str "../../../research/six-species-classification/condensed-returns/709c22918-100c00110/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/709c22918-100c00110/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/709c22918-100c00110/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row709C22918N100C00110
