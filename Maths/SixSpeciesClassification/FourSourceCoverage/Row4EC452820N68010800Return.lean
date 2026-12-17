import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row4EC452820N68010800

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x112040400000000,0xbfffffff0000ff330000000000f500ff00ff00ff0f0300000000000020330303000000004505040455555555,0xffffffff00000000ffff0004ffff000fff02ff00ff00ff00f0f4fffff0ffffffcdcccccccfffffffaabaaabbaaaaaaaa⟩,
    ⟨0x116000000000000,0xbfffffff0000ffff0000000000f500ff00ff00ff0f0300000000000020330303000000004505000055555555,0xffffffff00000000ffff0000ffff0000ff02ff00ff00ff00f0f4fffff0ffffffcdcccccccfffffffaabaaabbaaaaaaaa⟩,
    ⟨0x12040403000000,0xaaffffff0000ff330000ff0000f500ff00ff00ff0f0300000f00000020330303000000004505040455555555,0xffffffff01000000ffff0004ffff000fff02ff00ff00ff00f0f4fffff0ffffffcdcccccccfffffffaabaaabbaaaaaaaa⟩,
    ⟨0x16000003000000,0xaaffffff0000ffff0000ff0000f500ff00ff00ff0f0300000f00000020330303000000004505000055555555,0xffffffff01000000ffff0000ffff0000ff02ff00ff00ff00f0f4fffff0ffffffcdcccccccfffffffaabaaabbaaaaaaaa⟩ ]

condensed_return_refutation covered 0x4ec452820 0x68010800 records
  (include_str "../../../research/six-species-classification/four-gain/4ec452820-68010800/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/4ec452820-68010800/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/4ec452820-68010800/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row4EC452820N68010800
