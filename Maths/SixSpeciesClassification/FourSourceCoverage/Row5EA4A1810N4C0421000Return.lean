import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row5EA4A1810N4C0421000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x112000c00000000,0xffff00cc0000fbfb0000ffff00fb000000ff00000c0f000c0000000031110033333300335105555555555555,0xffffffff00000000ffff0004ffff0000ff04ffffff00fffff1f0f3f3ffffffffccceccccccccccccaafaaaaaaaaaaaaa⟩,
    ⟨0x116000000000000,0xffff00000000ffff0000ffff00fb000000ff00000c0f00000000000031110000333300005105555555555555,0xffffffff00000000ffff0000ffff0000ff04ffffff00fffff1f0f3f3ffffffffccceccccccccccccaafaaaaaaaaaaaaa⟩,
    ⟨0x12000c05000000,0xccff00cc0000fbfb0000ffff00fb000000ff00000c0f000c0000000031110033333300335105555555555555,0xffffffff01000303ffff0004ffff0000ff04ffffff00fffff1f0f3f3ffffffffccceccccccccccccaafaaaaaaaaaaaaa⟩,
    ⟨0x16000005000000,0xccff00000000ffff0000ffff00fb000000ff00000c0f00000000000031110000333300005105555555555555,0xffffffff01000303ffff0000ffff0000ff04ffffff00fffff1f0f3f3ffffffffccceccccccccccccaafaaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x5ea4a1810 0x4c0421000 records
  (include_str "../../../research/six-species-classification/four-gain/5ea4a1810-4c0421000/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/5ea4a1810-4c0421000/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/5ea4a1810-4c0421000/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row5EA4A1810N4C0421000
