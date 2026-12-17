import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row56AC22420N502400020

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x106005000000000,0xffff00f00000cfcf0000ffff008f000000ff00000b0b0f0f0f0f0f0f33113333000033334055005000000000,0xffffffff00000000ffff0010ffff0000ff10ffffff00fffff0f4f0f0f0f0f0f0cccecccccccfccccabaaafafffffffff⟩,
    ⟨0x116000000000000,0xffff00000000ffff0000ffff008f000000ff00000b0b0f0f0f0f0f0f33113333000033334055000000000000,0xffffffff00000000ffff0000ffff0000ff10ffffff00fffff0f4f0f0f0f0f0f0cccecccccccfccccabaaafafffffffff⟩,
    ⟨0x16000011000000,0xf0ff00000000ffff0000ffff008f000000ff00000b0b0f0f0f0f0f0f33113333330033334055000000000000,0xffffffff01000505ffff0000ffff0000ff10ffffff00fffff0f4f0f0f0f0f0f0cccecccccccfccccabaaafafffffffff⟩,
    ⟨0x6005011000000,0xf0ff00f00000cfcf0000ffff008f000000ff00000b0b0f0f0f0f0f0f33113333330033334055005000000000,0xffffffff01000505ffff0010ffff0000ff10ffffff00fffff0f4f0f0f0f0f0f0cccecccccccfccccabaaafafffffffff⟩ ]

condensed_return_refutation covered 0x56ac22420 0x502400020 records
  (include_str "../../../research/six-species-classification/four-gain/56ac22420-502400020/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/56ac22420-502400020/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/56ac22420-502400020/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row56AC22420N502400020
