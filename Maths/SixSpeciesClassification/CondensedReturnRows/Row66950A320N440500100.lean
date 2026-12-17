import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row66950A320N440500100

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1040208000000000,0xbfffaaaa0000dfff0000ffff00f00020000000000f0f0f0f000f0f0f20303030003030305000555555555555,0xffffffff00000000ffff2000ffff0000ff00ffcfff00ffcff0f0f0f0f0f0f0f0dfcfcfcfcfcfcfcfaaffaaaaaaaaaaaa⟩,
    ⟨0x240208003000000,0xaaffaaaa0000dfff0000ffff00f3002000f300000a0f0f0f000f0f0f20303030003030304100555555555555,0xffffffff01005555ffff2000ffff0000ff00ffcfff00ffcff0f0f0f0f3f0f0f0cfcfcfcfffcfcfcfaaffaaaaaaaaaaaa⟩,
    ⟨0x340208000000000,0xbfffaaaa0000dfff0000ffff00f30020000000000a0f0f0f000f0f0f20303030003030304100555555555555,0xffffffff00000000ffff2000ffff0000ff00ffcfff00ffcff1f0f0f0f0f0f0f0dfcfcfcfcfcfcfcfaaffaaaaaaaaaaaa⟩,
    ⟨0x40208030000000,0xaaffaaaa0000dfff0000ffff00f0002000f000000a0f0f0f0f0f0f0f20303030003030305000555555555555,0xffffffff10005555ffff2000ffff0000ff00ffcfff00ffcff0f0f0f0f0f0f0f0cfcfcfcfffcfcfcfaaffaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x66950a320 0x440500100 records
  (include_str "../../../research/six-species-classification/condensed-returns/66950a320-440500100/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/66950a320-440500100/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/66950a320-440500100/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row66950A320N440500100
