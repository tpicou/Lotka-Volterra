import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row36ACA1404N2A821000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x104000000080a000,0xdfff0fff0000dfcc0000cccc00ff00ff003300ff0b0f0a0f0a0a0a0a20333333333333335505050555555555,0xffffffff0000a000ffff2033ffff3333ff00ff00ffccff00f0f0f0f0f0f0f0f0dcccccccccccccccaaeaaaaaaaaaaaaa⟩,
    ⟨0x1040000020800000,0xdfff00ff0000dfcc0000ffcc00ff00ff003300ff0b0f000f0a0a0a0a20333333333333335505000555555555,0xffffffff20000000ffff0000ffff0000ff00ff00ffccff00f0f0f0f0f0f0f0f0dcccccccccccccccaaeaaaaaaaaaaaaa⟩,
    ⟨0x34000000080a000,0xdfff5fff0000dfcc0000cccc00ff00ff003300ff0a0f0a0f0a0a0a0a20333333333333335505050555555555,0xffffffff0000a000ffff2033ffff3333ff00ff00ffccff00f1f0f0f0f5f5f5f5cfccccccccccccccaaeaaaaaaaaaaaaa⟩,
    ⟨0x340000020800000,0xdfff00ff0000dfcc0000ffcc00ff00ff003300ff0a0f000f0a0a0a0a20333333333333335505000555555555,0xffffffff20000000ffff0000ffff0000ff00ff00ffccff00f1f0f0f0f5f5f5f5cfccccccccccccccaaeaaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x36aca1404 0x2a821000 records
  (include_str "../../../research/six-species-classification/condensed-returns/36aca1404-2a821000/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/36aca1404-2a821000/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/36aca1404-2a821000/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row36ACA1404N2A821000
