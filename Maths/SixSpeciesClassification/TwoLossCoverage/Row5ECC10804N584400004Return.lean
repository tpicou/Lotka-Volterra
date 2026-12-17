import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row5ECC10804N584400004

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x112004400000000,0xcfff00cc0000f3f30000ffff00f3000000ff00000c0d0f0f00000f0f23233333333333334055004400000000,0xffffffff00000000ffff000cffff0000ff0cffffff00fffff0f2f0f0f0f0f0f0ccdcccccccccccccabaabbbbffffffff⟩,
    ⟨0x116000000000000,0xcfff00000000ffff0000ffff00f3000000ff00000c0d0f0f00000f0f23233333333333334055000000000000,0xffffffff00000000ffff0000ffff0000ff0cffffff00fffff0f2f0f0f0f0f0f0ccdcccccccccccccabaabbbbffffffff⟩,
    ⟨0x12004405000000,0xccff00cc0000f3f30000ffff00f3000000ff00000c0d0f0f00000f0f23233333333333334055004400000000,0xffffffff03003333ffff000cffff0000ff0cffffff00fffff0f2f0f0f0f0f0f0ccdcccccccccccccabaabbbbffffffff⟩,
    ⟨0x16000005000000,0xccff00000000ffff0000ffff00f3000000ff00000c0d0f0f00000f0f23233333333333334055000000000000,0xffffffff03003333ffff0000ffff0000ff0cffffff00fffff0f2f0f0f0f0f0f0ccdcccccccccccccabaabbbbffffffff⟩ ]

condensed_return_refutation covered 0x5ecc10804 0x584400004 records
  (include_str "../../../research/six-species-classification/two-loss/5ecc10804-584400004/cover.cnf")
  (include_str "../../../research/six-species-classification/two-loss/5ecc10804-584400004/cover.lrat")
  (include_str "../../../research/six-species-classification/two-loss/5ecc10804-584400004/cover.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row5ECC10804N584400004
