import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row72C462918N12C000108

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1000200040008000,0xb0f0f0f00000f0000000550000f000f000ff00ff0f000f0f0f0f0f0f30000000303030304000500055005500,0xffffffff45000000ffff0000ffffaaffff00ff00ff00ff00f0f0f0f0f0f0f0f0cfcfffffcfcfcfcfbaffaaffaaffaaff⟩,
    ⟨0x1200020040008000,0xb2f3f3f30000f3000000550000f300f300ff00ff0f0000000f0f0f0f30000000303030304100510055005500,0xffffffff45000000ffff0000ffffaaffff00ff00ff00ff00f0f0f3f3f0f0f0f0cfcfffffcfcfcfcfbaffaaffaaffaaff⟩,
    ⟨0x250020040008000,0xb2f3f3f30000f3510000550000c300f300ff00ff0f0500000f0f0f0f30100000303030304100510055005500,0xffffffff45000000ffff0000ffffaaffff10ff00ff00ff00f0f0f3f3f0f0f0f0cfcfffffcfcfcfcfbaffaaffaaffaaff⟩,
    ⟨0x50200040008000,0xb0f0f0f00000f0500000550000c000f000ff00ff0f050f0f0f0f0f0f30100000303030304000500055005500,0xffffffff45000000ffff0000ffffaaffff10ff00ff00ff00f0f0f0f0f0f0f0f0cfcfffffcfcfcfcfbaffaaffaaffaaff⟩ ]

condensed_return_refutation covered 0x72c462918 0x12c000108 records
  (include_str "../../../research/six-species-classification/condensed-returns/72c462918-12c000108/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/72c462918-12c000108/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/72c462918-12c000108/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row72C462918N12C000108
