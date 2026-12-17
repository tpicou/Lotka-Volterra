import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row666898220N224000220

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x104002210100000,0xff0fffff0000f1f50000f0f000fb00aa00ff00ff0c0f0f0f0f0f0f0f31310000303000005505555500000000,0xffffffff00500000ffff000affff0f0fff04ff00ff00ff00f1f0f0f0f0f0f0f0ccceccffcccfccffaafaaaaaffffffff⟩,
    ⟨0x106000010100000,0xff0fffff0000ffff0000f0f000fb000000ff00ff0c0f0f0f0f0f0f0f31310000303000005505555500000000,0xffffffff00500000ffff0000ffff0000ff04ff00ff00ff00f1f0f0f0f0f0f0f0ccceccffcccfccffaafaaaaaffffffff⟩,
    ⟨0x114002200000000,0xffffffff0000f1f50000000000fb00aa00ff00ff0c0f0f0f0f0f0f0f31310000000000005505555500000000,0xffffffff00000000ffff000affff0f0fff04ff00ff00ff00f1f0f0f0f0f0f0f0ccceccffcccfccffaafaaaaaffffffff⟩,
    ⟨0x116000000000000,0xffffffff0000ffff0000000000fb000000ff00ff0c0f0f0f0f0f0f0f31310000000000005505555500000000,0xffffffff00000000ffff0000ffff0000ff04ff00ff00ff00f1f0f0f0f0f0f0f0ccceccffcccfccffaafaaaaaffffffff⟩ ]

condensed_return_refutation covered 0x666898220 0x224000220 records
  (include_str "../../../research/six-species-classification/four-gain/666898220-224000220/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/666898220-224000220/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/666898220-224000220/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row666898220N224000220
