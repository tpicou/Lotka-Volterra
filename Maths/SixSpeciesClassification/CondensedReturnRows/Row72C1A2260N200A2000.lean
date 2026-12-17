import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row72C1A2260N200A2000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x110800800000c000,0x9ddd9ddd00009ddd0000000000dd000c000000cc0d000c0800000c0030333033333333334044404444444444,0xffffffff00004000ffff4000ffffffffff00ffb0ff33ff33f0fff0f0f3fff3ffcdccccccccccccccbfbbbbbbbbbbbbbb⟩,
    ⟨0x1108408000000000,0xdddddddd00009ddd0000000000dd004c000000000d000c080000000030333033333333334044404444444444,0xffffffff00000000ffff4000ffffffffff00ffb0ff33ff33f0fff0f0f3fff3ffcdccccccccccccccbfbbbbbbbbbbbbbb⟩,
    ⟨0x40800800000c000,0x9ddd9ddd00009ddd0000000000cc000c000000cc0c000c0800000c0033333033333333334044404444444444,0xffffffff00004000ffff4000ffffffffff00ffb0ff33ff33f0fff0f0f3fff3ffccccccccccccccccbfbbbbbbbbbbbbbb⟩,
    ⟨0x408408000000000,0xdddddddd00009ddd0000000000cc004c000000000c000c080000000033333033333333334044404444444444,0xffffffff00000000ffff4000ffffffffff00ffb0ff33ff33f0fff0f0f3fff3ffccccccccccccccccbfbbbbbbbbbbbbbb⟩ ]

condensed_return_refutation covered 0x72c1a2260 0x200a2000 records
  (include_str "../../../research/six-species-classification/condensed-returns/72c1a2260-200a2000/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/72c1a2260-200a2000/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/72c1a2260-200a2000/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row72C1A2260N200A2000
