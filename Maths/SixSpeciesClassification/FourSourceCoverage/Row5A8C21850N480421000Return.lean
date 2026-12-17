import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row5A8C21850N480421000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x112000c00000000,0xffff00cc0000bbbb0000ffff00b3000000ff0000080f000c0000000031313333333333335505555555555555,0xffffffff00000000ffff0004ffff0000ff04ffffff00fffff1f0f3f3ffffffffccceccccccccccccaabaaaaaaaaaaaaa⟩,
    ⟨0x116000000000000,0xffff00000000ffff0000ffff00b3000000ff0000080f00000000000031313333333333335505555555555555,0xffffffff00000000ffff0000ffff0000ff04ffffff00fffff1f0f3f3ffffffffccceccccccccccccaabaaaaaaaaaaaaa⟩,
    ⟨0x12000c05000000,0xccff00cc0000bbbb0000ffff00b3000000ff0000080f000c0000000031313333333333335505555555555555,0xffffffff01000303ffff0004ffff0000ff04ffffff00fffff1f0f3f3ffffffffccceccccccccccccaabaaaaaaaaaaaaa⟩,
    ⟨0x16000005000000,0xccff00000000ffff0000ffff00b3000000ff0000080f00000000000031313333333333335505555555555555,0xffffffff01000303ffff0000ffff0000ff04ffffff00fffff1f0f3f3ffffffffccceccccccccccccaabaaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x5a8c21850 0x480421000 records
  (include_str "../../../research/six-species-classification/four-gain/5a8c21850-480421000/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/5a8c21850-480421000/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/5a8c21850-480421000/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row5A8C21850N480421000
