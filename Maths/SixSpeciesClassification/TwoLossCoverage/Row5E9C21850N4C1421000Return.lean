import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row5E9C21850N4C1421000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x112000c00000000,0xddff00cc00009b9b0000ffff0093000000ff0000080f000c0000000031313333333333334005454500005555,0xffffffff00000000ffff0004ffff0000ff04ffffff00fffff1f0f3f3ffffffffccceccccccccccccaabaaaaaaaaaaaaa⟩,
    ⟨0x116000000000000,0xddff00000000dfdf0000ffff0093000000ff0000080f00000000000031313333333333334005454500005555,0xffffffff00000000ffff0000ffff0000ff04ffffff00fffff1f0f3f3ffffffffccceccccccccccccaabaaaaaaaaaaaaa⟩,
    ⟨0x12000c05000000,0xccff00cc00009b9b0000ffff0093000000ff0000080f000c0000000031313333333333334005454500005555,0xffffffff01000303ffff0004ffff0000ff04ffffff00fffff1f0f3f3ffffffffccceccccccccccccaabaaaaaaaaaaaaa⟩,
    ⟨0x16000005000000,0xccff00000000dfdf0000ffff0093000000ff0000080f00000000000031313333333333334005454500005555,0xffffffff01000303ffff0000ffff0000ff04ffffff00fffff1f0f3f3ffffffffccceccccccccccccaabaaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x5e9c21850 0x4c1421000 records
  (include_str "../../../research/six-species-classification/two-loss/5e9c21850-4c1421000/cover.cnf")
  (include_str "../../../research/six-species-classification/two-loss/5e9c21850-4c1421000/cover.lrat")
  (include_str "../../../research/six-species-classification/two-loss/5e9c21850-4c1421000/cover.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row5E9C21850N4C1421000
