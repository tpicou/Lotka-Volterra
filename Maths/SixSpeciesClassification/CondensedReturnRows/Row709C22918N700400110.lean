import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row709C22918N700400110

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1020000040800000,0xf03000300000f0ff0000ffff00df000000ff00000f0f0f0f0f0f0f0f20303030303030305055000000550000,0xffffffff00cf00cfffff0000ffff0000ff20ff30ff00ff00f0f0f0f0f0f0f0f0dfcfcfcfcfcfcfcfaaaaffffffaaffff⟩,
    ⟨0x1020400000804000,0xf03050300000f0ff000000ff00df004500ff00550f0f0f0f0f0f0f0f20303030303030305055000000550000,0xffffffff00cf00cfffff0000ffff5500ff20ff30ff00ff00f0f0f0f0f0f0f0f0dfcfcfcfcfcfcfcfaaaaffffffaaffff⟩,
    ⟨0x320000040800000,0xf33000300000f3ff0000ffff00df000000ff00000a0f0f0f0f0f0f0f20303030303030305155000000550000,0xffffffff00cf00cfffff0000ffff0000ff20ff30ff00ff00f1f0f0f0f0f0f0f0dfcfcfcfcfcfcfcfaaaaffffffaaffff⟩,
    ⟨0x320400000804000,0xf33051300000f3ff000000ff00df004500ff00550a0f0f0f0f0f0f0f20303030303030305155000000550000,0xffffffff00cf00cfffff0000ffff5500ff20ff30ff00ff00f1f0f0f0f0f0f0f0dfcfcfcfcfcfcfcfaaaaffffffaaffff⟩ ]

condensed_return_refutation covered 0x709c22918 0x700400110 records
  (include_str "../../../research/six-species-classification/condensed-returns/709c22918-700400110/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/709c22918-700400110/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/709c22918-700400110/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row709C22918N700400110
