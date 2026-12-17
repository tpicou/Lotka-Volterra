import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row5AA168408N12A008008

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x10000a0048000000,0xf303ff0f0000dc0c0000cccc00ff00ff00ff00ff0d0005000f000f0023033303333333335500550005000500,0xffffffff0c0c0000ffff2333ffff3333ff00ff00ff00ff00f0f3fafff0f0f0f0dcccccccccccccccaaffaaffeaffaaff⟩,
    ⟨0x10400a0008400000,0xf3f3ffff0000dccc0000cccc00ff00ff000f000f0d0c05000f0f0f0f23333333333333335500550005000500,0xffffffff0c0c0000ffff2333ffff3333ff00ff00ff40ff00f0f3fafff0f0f0f0dcccccccccccccccaaffaaffeaffaaff⟩,
    ⟨0x1200000048000000,0xf303ff0f0000df0f0000cccc00ff00ff00ff00ff0d0000000f000f0023033303333333335500550005000500,0xffffffff0c0c0000ffff0000ffff0000ff00ff00ff00ff00f2f3f0fff0f0f0f0dcccccccccccccccaaffaaffeaffaaff⟩,
    ⟨0x1240000008400000,0xf3f3ffff0000dfcf0000cccc00ff00ff000f000f0d0c00000f0f0f0f23333333333333335500550005000500,0xffffffff0c0c0000ffff0000ffff0000ff00ff00ff40ff00f2f3f0fff0f0f0f0dcccccccccccccccaaffaaffeaffaaff⟩ ]

condensed_return_refutation covered 0x5aa168408 0x12a008008 records
  (include_str "../../../research/six-species-classification/condensed-returns/5aa168408-12a008008/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/5aa168408-12a008008/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/5aa168408-12a008008/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row5AA168408N12A008008
