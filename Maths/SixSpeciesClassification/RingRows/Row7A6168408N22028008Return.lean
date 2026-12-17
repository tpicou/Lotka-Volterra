import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.RingRows.Row7A6168408N22028008

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x1200000048000000,0xbfffffff0000dfff0000cccc00ff000f00ff00ff0f0000000400000030003333333333334500050055005500,0xffffffff40000000ffff0000ffff0000ff00ff00ff00ff00f0f0f0f0fafffaffcfcfccccccccccccbaffaaffaaffaaff⟩,
    ⟨0x200500048000000,0xbfffffff0000cfcf0000cccc00cf00ff00ff00ff0f000f000400000030003333333333334500050055005500,0xffffffff40000000ffff3000ffff3333ff00ff00ff00ff00f0f0f0f0fafffaffcfcfccccccccccccaafffaffaaffaaff⟩,
    ⟨0x240005048000000,0xbfffffff0000cfcf0000cccc00cf000f00ff00ff0f0f0f0f0400000020303333333333334500050055005500,0xffffffff40000000ffff0030ffff3333ff00ff50ff00ff00f0f0f0f0fafffaffcfcfccccccccccccaafffaffaaffaaff⟩,
    ⟨0x250000048000000,0xbfffffff0000dfff0000cccc00cf000f00ff00ff0f0f00000400000020303333333333334500050055005500,0xffffffff40000000ffff0000ffff0000ff10ff00ff00ff00f0f0f0f0fafffaffcfcfccccccccccccbaffaaffaaffaaff⟩ ]

condensed_return_refutation covered 0x7a6168408 0x22028008 records
  (include_str "../../../research/six-species-classification/ring-rows/7a6168408-22028008/cover.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/7a6168408-22028008/cover.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/7a6168408-22028008/cover.rules")

end Maths.SixSpeciesClassification.RingRows.Row7A6168408N22028008
