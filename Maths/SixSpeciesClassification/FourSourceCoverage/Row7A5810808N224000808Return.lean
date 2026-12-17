import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row7A5810808N224000808

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x102004410100000,0xff0fffff0000f3f30000f0f000fd00cc00ff00ff0a0f0f0f0f0f0f0f33033333000000005151000050500000,0xffffffff00300000ffff000cffff0f0fff02ff00ff00ff00f1f0f0f0f0f0f0f0ccfcccccffffffffaaaeffffafafffff⟩,
    ⟨0x106000010100000,0xff0fffff0000ffff0000f0f000fd000000ff00ff0a0f0f0f0f0f0f0f33033333000000005151000050500000,0xffffffff00300000ffff0000ffff0000ff02ff00ff00ff00f1f0f0f0f0f0f0f0ccfcccccffffffffaaaeffffafafffff⟩,
    ⟨0x112004400000000,0xffffffff0000f3f30000000000fd00cc00ff00ff0a0f0f0f0000000033033333000000005151000000000000,0xffffffff00000000ffff000cffff0f0fff02ff00ff00ff00f1f0f0f0f0f0f0f0ccfcccccffffffffaaaeffffafafffff⟩,
    ⟨0x116000000000000,0xffffffff0000ffff0000000000fd000000ff00ff0a0f0f0f0000000033033333000000005151000000000000,0xffffffff00000000ffff0000ffff0000ff02ff00ff00ff00f1f0f0f0f0f0f0f0ccfcccccffffffffaaaeffffafafffff⟩ ]

condensed_return_refutation covered 0x7a5810808 0x224000808 records
  (include_str "../../../research/six-species-classification/four-gain/7a5810808-224000808/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/7a5810808-224000808/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/7a5810808-224000808/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row7A5810808N224000808
