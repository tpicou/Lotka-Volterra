import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row6A8503310N400500100

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x42400002000c000,0xb5f500000000b5f50000b5f500c4000000e000c00f030f0f0f0f0f0f31310000103030305010505050505050,0xffffffff4000ffffffff0000ffff4000ff33ff3fff00ff3ff0f4f0f0f0f0f0f0cccccfcfefcfcfcfafefafafafafafaf⟩,
    ⟨0x424000060000000,0xb5f500000000f5f50000f5f500c4000000e000000f030f0f0f0f0f0f31310000103030305010505050505050,0xffffffff4000ffffffff0000ffff0000ff33ff3fff00ff3ff0f4f0f0f0f0f0f0cccccfcfefcfcfcfafefafafafafafaf⟩,
    ⟨0x6000002000c000,0xb5f500000000b5f50000b5f500c0000000e000c00f0f0f0f0f0f0f0f30300000103030305010505050505050,0xffffffff4000ffffffff0000ffff4000ff33ff3fff00ff3ff0f0f0f0f0f0f0f0cccccfcfefcfcfcfafefafafafafafaf⟩,
    ⟨0x60000060000000,0xb5f500000000f5f50000f5f500c0000000e000000f0f0f0f0f0f0f0f30300000103030305010505050505050,0xffffffff4000ffffffff0000ffff0000ff33ff3fff00ff3ff0f0f0f0f0f0f0f0cccccfcfefcfcfcfafefafafafafafaf⟩ ]

condensed_return_refutation covered 0x6a8503310 0x400500100 records
  (include_str "../../../research/six-species-classification/condensed-returns/6a8503310-400500100/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/6a8503310-400500100/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/6a8503310-400500100/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row6A8503310N400500100
