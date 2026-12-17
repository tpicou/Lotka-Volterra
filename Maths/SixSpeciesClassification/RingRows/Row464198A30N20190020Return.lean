import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.RingRows.Row464198A30N20190020

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x100008a044000000,0xf0f0ffff0000df5f0000450500dc00cc004c00cc0f0f030f0505030f23333333333333335050555500000000,0xffffffff05010000ffff2020ffff30f0ff23ff33ff33ff33f0f0fcf0f0f0fcf0dcccccccccccccccafabaaaaffffffff⟩,
    ⟨0x1000280044000000,0xf0f0ffff0000df0f0000450500dc00fc004c00fc0f0f030f0505030f23333333333333335050555500000000,0xffffffff05010000ffff2020ffff30f0ff00ff00ff00ff00f0f0fcf0f0f0fcf0dcccccccccccccccafabaaaaffffffff⟩,
    ⟨0x140008a000000000,0xfcfcffff0000dd5d0000000000dc00cc000c00cc0d0d030f0000030f23333333333333335050555500000000,0xffffffff00000000ffff2020ffff30f0ff23ff33ff33ff33f0f0fcf0f0f0fcf0dcccccccccccccccafabaaaaffffffff⟩,
    ⟨0x1400280000000000,0xfcfcffff0000dd0d0000000000dc00fc000c00fc0d0d030f0000030f23333333333333335050555500000000,0xffffffff00000000ffff2020ffff30f0ff00ff00ff00ff00f0f0fcf0f0f0fcf0dcccccccccccccccafabaaaaffffffff⟩ ]

condensed_return_refutation covered 0x464198a30 0x20190020 records
  (include_str "../../../research/six-species-classification/ring-rows/464198a30-20190020/cover.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/464198a30-20190020/cover.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/464198a30-20190020/cover.rules")

end Maths.SixSpeciesClassification.RingRows.Row464198A30N20190020
