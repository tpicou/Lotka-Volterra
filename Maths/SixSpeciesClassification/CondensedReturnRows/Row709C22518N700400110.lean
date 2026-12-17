import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row709C22518N700400110

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1020000040800000,0xd03000300000f0f30000c0f300d1000000d100000f0f0f0f0f0f0f0f20303030303030305051000000510000,0xffffffff00cf00cfffff0000ffff0000ff20ff30ff00ff00f0f0f0f0f0f0f0f0dfcfcfcfcfcfcfcfaaaaffffffaaffff⟩,
    ⟨0x1020400000804000,0xf03050300000f0f3000000f300d3004500f300550f0f0f0f0f0f0f0f20303030303030305051000000510000,0xffffffff00cf00cfffff0000ffff5500ff20ff30ff00ff00f0f0f0f0f0f0f0f0dfcfcfcfcfcfcfcfaaaaffffffaaffff⟩,
    ⟨0x320000040800000,0xf33000300000f3f30000c0f300d3000000f300000a0f0f0f0f0f0f0f20303030303030305151000000510000,0xffffffff00cf00cfffff0000ffff0000ff20ff30ff00ff00f1f0f0f0f0f0f0f0dfcfcfcfcfcfcfcfaaaaffffffaaffff⟩,
    ⟨0x320400000804000,0xf33055300000f3f3000000f300d3004500f300550a0f0f0f0f0f0f0f20303030303030305151000000510000,0xffffffff00cf00cfffff0000ffff5500ff20ff30ff00ff00f1f0f0f0f0f0f0f0dfcfcfcfcfcfcfcfaaaaffffffaaffff⟩ ]

condensed_return_refutation covered 0x709c22518 0x700400110 records
  (include_str "../../../research/six-species-classification/condensed-returns/709c22518-700400110/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/709c22518-700400110/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/709c22518-700400110/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row709C22518N700400110
