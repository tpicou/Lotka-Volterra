import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.RingRows.Row5EC158A08N58C008008

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x100048000a000000,0xdc0ccccc0000f3030000ff0f00ff00cf00ff000f0d000f0005000f0023333333333333335000040055000500,0xffffffff23333333ffff0c0cffff0000ff00ff00ff00ff00f0f0f0f0f2fff0f0dcccccccccccccccaabffaffaaffbaff⟩,
    ⟨0x104008400a000000,0xdccccccc0000f3f30000ffff00ff000f00ff000f0d0c0f0f05000f0f23333333333333335000040055000500,0xffffffff23333333ffff0c0cffff0000ff00ff50ff00ff10f0f0f0f0f2fff0f0dcccccccccccccccaabffaffaaffbaff⟩,
    ⟨0x1200480000000000,0xdf0fcccc0000f3030000ff0f00ff00cf0000000f0d000f0000000f0023333333333333335500040000000000,0xffffffff00000000ffff0c0cffff0000ff00ff00ff00ff00f2f3f0f0f0f0f0f0dcccccccccccccccaabffaffaaffbaff⟩,
    ⟨0x1240084000000000,0xdfcfcccc0000f3f30000ffff00ff000f0000000f0d0c0f0f00000f0f23333333333333335500040000000000,0xffffffff00000000ffff0c0cffff0000ff00ff50ff00ff10f2f3f0f0f0f0f0f0dcccccccccccccccaabffaffaaffbaff⟩ ]

condensed_return_refutation covered 0x5ec158a08 0x58c008008 records
  (include_str "../../../research/six-species-classification/ring-rows/5ec158a08-58c008008/cover.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/5ec158a08-58c008008/cover.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/5ec158a08-58c008008/cover.rules")

end Maths.SixSpeciesClassification.RingRows.Row5EC158A08N58C008008
