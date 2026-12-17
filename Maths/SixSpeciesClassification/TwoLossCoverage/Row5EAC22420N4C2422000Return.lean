import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row5EAC22420N4C2422000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x114000a00000000,0xbbff00aa0000dddd0000ffff00dd000000ff0000080f000a0000000020033333000033335151555555555555,0xffffffff00000000ffff0002ffff0000ff02ffffff00fffff1f0f5f5ffffffffccdcccccccccccccaaaeaaaaaaaaaaaa⟩,
    ⟨0x116000000000000,0xbbff00000000ffff0000ffff00dd000000ff0000080f00000000000020033333000033335151555555555555,0xffffffff00000000ffff0000ffff0000ff02ffffff00fffff1f0f5f5ffffffffccdcccccccccccccaaaeaaaaaaaaaaaa⟩,
    ⟨0x14000a03000000,0xaaff00aa0000dddd0000ffff00dd000000ff0000080f000a0000000020033333000033335151555555555555,0xffffffff01000505ffff0002ffff0000ff02ffffff00fffff1f0f5f5ffffffffccdcccccccccccccaaaeaaaaaaaaaaaa⟩,
    ⟨0x16000003000000,0xaaff00000000ffff0000ffff00dd000000ff0000080f00000000000020033333000033335151555555555555,0xffffffff01000505ffff0000ffff0000ff02ffffff00fffff1f0f5f5ffffffffccdcccccccccccccaaaeaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x5eac22420 0x4c2422000 records
  (include_str "../../../research/six-species-classification/two-loss/5eac22420-4c2422000/cover.cnf")
  (include_str "../../../research/six-species-classification/two-loss/5eac22420-4c2422000/cover.lrat")
  (include_str "../../../research/six-species-classification/two-loss/5eac22420-4c2422000/cover.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row5EAC22420N4C2422000
