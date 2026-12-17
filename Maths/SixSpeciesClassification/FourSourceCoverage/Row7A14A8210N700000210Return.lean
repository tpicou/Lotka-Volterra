import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row7A14A8210N700000210

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x104101000220000,0xf5f5f0f00000ff0f0000ffff00fb00ff00ff00ff0c0f0f0f0f0f0f0f31313030000000005505000055550000,0xffffffff000a0f0fffff0050ffff0000ff04ff00ff00ff00f1f0f0f0f0f0f0f0cccecccfccffccffaafaffffaaaaffff⟩,
    ⟨0x106101000000000,0xfffff0f00000ff0f0000ffff00fb00ff00ff00ff0c0f0f0f0f0f0f0f31313030000000005505000055550000,0xffffffff00000000ffff0050ffff0000ff04ff00ff00ff00f1f0f0f0f0f0f0f0cccecccfccffccffaafaffffaaaaffff⟩,
    ⟨0x114000000220000,0xf5f500000000ffff0000ffff00fb00ff00ff00ff0c0f0f0f0f0f0f0f31310000000000005505000055550000,0xffffffff000a0f0fffff0000ffff0000ff04ff00ff00ff00f1f0f0f0f0f0f0f0cccecccfccffccffaafaffffaaaaffff⟩,
    ⟨0x116000000000000,0xffff00000000ffff0000ffff00fb00ff00ff00ff0c0f0f0f0f0f0f0f31310000000000005505000055550000,0xffffffff00000000ffff0000ffff0000ff04ff00ff00ff00f1f0f0f0f0f0f0f0cccecccfccffccffaafaffffaaaaffff⟩ ]

condensed_return_refutation covered 0x7a14a8210 0x700000210 records
  (include_str "../../../research/six-species-classification/four-gain/7a14a8210-700000210/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/7a14a8210-700000210/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/7a14a8210-700000210/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row7A14A8210N700000210
