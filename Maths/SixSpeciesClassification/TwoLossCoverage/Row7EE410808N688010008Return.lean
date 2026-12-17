import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row7EE410808N688010008

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x102040400500000,0xcfcfcccc0000ff330000ffff00fd00ff000000ff0f030000000f000022333333333333334545444400000000,0xffffffff00303333ffff000cffff0000ff02ff00ff00ff00f0fcfffff0f0ffffcdccccccccccccccaababbbbffffffff⟩,
    ⟨0x106000000500000,0xcfcf00000000ffff0000ffff00fd00ff000000ff0f030000000f000022330000333300004545000000000000,0xffffffff00303333ffff0000ffff0000ff02ff00ff00ff00f0fcfffff0f0ffffcdccccccccccccccaababbbbffffffff⟩,
    ⟨0x112040400000000,0xffffcccc0000ff330000ffff00fd00ff000000ff0f0300000000000022333333333333334545444400000000,0xffffffff00000000ffff000cffff0000ff02ff00ff00ff00f0fcfffff0f0ffffcdccccccccccccccaababbbbffffffff⟩,
    ⟨0x116000000000000,0xffff00000000ffff0000ffff00fd00ff000000ff0f0300000000000022330000333300004545000000000000,0xffffffff00000000ffff0000ffff0000ff02ff00ff00ff00f0fcfffff0f0ffffcdccccccccccccccaababbbbffffffff⟩ ]

condensed_return_refutation covered 0x7ee410808 0x688010008 records
  (include_str "../../../research/six-species-classification/two-loss/7ee410808-688010008/cover.cnf")
  (include_str "../../../research/six-species-classification/two-loss/7ee410808-688010008/cover.lrat")
  (include_str "../../../research/six-species-classification/two-loss/7ee410808-688010008/cover.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row7EE410808N688010008
