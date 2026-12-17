import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row34E528420N14E100000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x10480a0000000000,0xbafa0afa0000d8cc000000cc00f200fa000000000d0f000f0f0f000f23333333033333335505550555555555,0xffffffff00000000ffff2333ffff0333ff0cff00ff0cff00f0f0faf0f0f0f0f0dcccccccccccccccaafaaafaaaaaaaaa⟩,
    ⟨0x1248000000000000,0xbafa0afa0000dacc000000cc00f200fa000000000d0f000f0f0f000f23333333033333335505050555555555,0xffffffff00000000ffff0000ffff0000ff0cff00ff0cff00f2f0f0f0f0f0f0f0dcccccccccccccccaafaaafaaaaaaaaa⟩,
    ⟨0x248000030000000,0xaafa0afa0000cacc0000f0cc00f200fa00f000f00d0f000f0f0f000f23333333033333335505050555555555,0xffffffff15050505ffff0000ffff0000ff0cff00ff0cff00f2f0f0f0f0f0f0f0ccccccccfcccccccaafaaafaaaaaaaaa⟩,
    ⟨0x480a0030000000,0xaafa0afa0000c8cc0000f0cc00f200fa00f000f00d0f000f0f0f000f23333333033333335505550555555555,0xffffffff15050505ffff2333ffff0333ff0cff00ff0cff00f0f0faf0f0f0f0f0ccccccccfcccccccaafaaafaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x34e528420 0x14e100000 records
  (include_str "../../../research/six-species-classification/condensed-returns/34e528420-14e100000/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/34e528420-14e100000/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/34e528420-14e100000/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row34E528420N14E100000
