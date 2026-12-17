import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row5EAC12420N4C2412000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x114000a00000000,0xbbff00aa0000dddd0000ffff00dd000000ff0000080f000a0000000020233333000033335151555555555555,0xffffffff00000000ffff0022ffff0000ff22ffffff00fffff1f0f5f5ffffffffccdcccccccccccccaaaeaaaaaaaaaaaa⟩,
    ⟨0x116000000000000,0xbbff00000000dfdf0000ffff00dd000000ff0000080f00000000000020033333000033335151555555555555,0xffffffff00000000ffff0000ffff0000ff22ffffff00fffff1f0f5f5ffffffffccdcccccccccccccaaaeaaaaaaaaaaaa⟩,
    ⟨0x14000a03000000,0xaaff00aa0000dddd0000ffff00dd000000ff0000080f000a0000000020233333000033335151555555555555,0xffffffff01005555ffff0022ffff0000ff22ffffff00fffff1f0f5f5ffffffffccdcccccccccccccaaaeaaaaaaaaaaaa⟩,
    ⟨0x16000003000000,0xaaff00000000dfdf0000ffff00dd000000ff0000080f00000000000020033333000033335151555555555555,0xffffffff01005555ffff0000ffff0000ff22ffffff00fffff1f0f5f5ffffffffccdcccccccccccccaaaeaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x5eac12420 0x4c2412000 records
  (include_str "../../../research/six-species-classification/two-loss/5eac12420-4c2412000/cover.cnf")
  (include_str "../../../research/six-species-classification/two-loss/5eac12420-4c2412000/cover.lrat")
  (include_str "../../../research/six-species-classification/two-loss/5eac12420-4c2412000/cover.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row5EAC12420N4C2412000
