import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row7A5910802NA4800002

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x106000000500000,0xcfcfffff0000ffff000000f000cf00ff000000000b0b0f0f000f000f33310000333333334055000000500000,0xffffffff00300000ffff0000ffff0000ff30ff00fffffffff0f4f0f0f0f0f0f0ccceccccccccccccabaaffffafafffff⟩,
    ⟨0x116000000000000,0xffffffff0000ffff0000000000cf00ff000000000b0b0f0f0000000033310000333333334055000000000000,0xffffffff00000000ffff0000ffff0000ff30ff00fffffffff0f4f0f0f0f0f0f0ccceccccccccccccabaaffffafafffff⟩,
    ⟨0x16110000000000,0xffffffff0000f0ff0000000000cf00ff000000000b0b0f0f0000000033313300333333334055000000000000,0xffffffff00000000ffff0300ffff0f0fff30ff00fffffffff0f4f0f0f0f0f0f0ccceccccccccccccabaaffffafafffff⟩,
    ⟨0x6110000500000,0xcfcfffff0000f0ff000000f000cf00ff000000000b0b0f0f000f000f33313300333333334055000000500000,0xffffffff00300000ffff0300ffff0f0fff30ff00fffffffff0f4f0f0f0f0f0f0ccceccccccccccccabaaffffafafffff⟩ ]

condensed_return_refutation covered 0x7a5910802 0xa4800002 records
  (include_str "../../../research/six-species-classification/four-gain/7a5910802-a4800002/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/7a5910802-a4800002/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/7a5910802-a4800002/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row7A5910802NA4800002
