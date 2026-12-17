import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row5EAC22402N582400002

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x106005000000000,0xf3ff00f00000cfcf0000ffff00c7000000ff00000b0b0f0f0f0f0f0f30313333000033334055005000000000,0xffffffff00000000ffff0030ffff0000ff30ffffff00fffff0f4f0f0f0f0f0f0ccceccccccccccccabaaafafffffffff⟩,
    ⟨0x116000000000000,0xf3ff00000000ffff0000ffff00c7000000ff00000b0b0f0f0f0f0f0f30313333000033334055000000000000,0xffffffff00000000ffff0000ffff0000ff30ffffff00fffff0f4f0f0f0f0f0f0ccceccccccccccccabaaafafffffffff⟩,
    ⟨0x16000011000000,0xf0ff00000000ffff0000ffff00c7000000ff00000b0b0f0f0f0f0f0f30313333000033334055000000000000,0xffffffff03000f0fffff0000ffff0000ff30ffffff00fffff0f4f0f0f0f0f0f0ccceccccccccccccabaaafafffffffff⟩,
    ⟨0x6005011000000,0xf0ff00f00000cfcf0000ffff00c7000000ff00000b0b0f0f0f0f0f0f30313333000033334055005000000000,0xffffffff03000f0fffff0030ffff0000ff30ffffff00fffff0f4f0f0f0f0f0f0ccceccccccccccccabaaafafffffffff⟩ ]

condensed_return_refutation covered 0x5eac22402 0x582400002 records
  (include_str "../../../research/six-species-classification/two-loss/5eac22402-582400002/cover.cnf")
  (include_str "../../../research/six-species-classification/two-loss/5eac22402-582400002/cover.lrat")
  (include_str "../../../research/six-species-classification/two-loss/5eac22402-582400002/cover.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row5EAC22402N582400002
