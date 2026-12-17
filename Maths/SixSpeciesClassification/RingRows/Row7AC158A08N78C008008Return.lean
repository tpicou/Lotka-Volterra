import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.RingRows.Row7AC158A08N78C008008

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x100048000a000000,0xdc0ccccc0000d3030000df0f00ff00cf00ff000f0d000d0005000d0023333333333333335500050055000500,0xffffffff23333333ffff0c0cffff0000ff00ff00ff00ff00f0f0f0f0f2fff0f0dcccccccccccccccaaffeaffaaffaaff⟩,
    ⟨0x104008400a000000,0xdccccccc0000f3f30000ffff00ff000f00ff000f0d0c0f0f05000f0f23333333333333335500050055000500,0xffffffff23333333ffff0c0cffff0000ff00ff40ff00ff00f0f0f0f0f2fff0f0dcccccccccccccccaaffeaffaaffaaff⟩,
    ⟨0x1200480000000000,0xdf0fcccc0000d3030000df0f00ff00cf0000000f0d000d0000000d0023333333333333335500050000000500,0xffffffff00000000ffff0c0cffff0000ff00ff00ff00ff00f2f3f0f0f0f0f0f0dcccccccccccccccaaffeaffaaffaaff⟩,
    ⟨0x1240084000000000,0xdfcfcccc0000f3f30000ffff00ff000f0000000f0d0c0f0f00000f0f23333333333333335500050000000500,0xffffffff00000000ffff0c0cffff0000ff00ff40ff00ff00f2f3f0f0f0f0f0f0dcccccccccccccccaaffeaffaaffaaff⟩ ]

condensed_return_refutation covered 0x7ac158a08 0x78c008008 records
  (include_str "../../../research/six-species-classification/ring-rows/7ac158a08-78c008008/cover.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/7ac158a08-78c008008/cover.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/7ac158a08-78c008008/cover.rules")

end Maths.SixSpeciesClassification.RingRows.Row7AC158A08N78C008008
