import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row56AC22420N442422000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x114000a00000000,0xffff00aa0000dddd0000ffff00dd000000ff0000080f000a0000000033033333000033335151555555555555,0xffffffff00000000ffff0002ffff0000ff02ffffff00fffff1f0f5f5ffffffffccdcccccccccccccaaaeaaaaaaaaaaaa⟩,
    ⟨0x116000000000000,0xffff00000000ffff0000ffff00dd000000ff0000080f00000000000033033333000033335151555555555555,0xffffffff00000000ffff0000ffff0000ff02ffffff00fffff1f0f5f5ffffffffccdcccccccccccccaaaeaaaaaaaaaaaa⟩,
    ⟨0x14000a03000000,0xaaff00aa0000dddd0000ffff00dd000000ff0000080f000a0000000033033333330033335151555555555555,0xffffffff01000505ffff0002ffff0000ff02ffffff00fffff1f0f5f5ffffffffccdcccccccccccccaaaeaaaaaaaaaaaa⟩,
    ⟨0x16000003000000,0xaaff00000000ffff0000ffff00dd000000ff0000080f00000000000033033333330033335151555555555555,0xffffffff01000505ffff0000ffff0000ff02ffffff00fffff1f0f5f5ffffffffccdcccccccccccccaaaeaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x56ac22420 0x442422000 records
  (include_str "../../../research/six-species-classification/four-gain/56ac22420-442422000/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/56ac22420-442422000/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/56ac22420-442422000/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row56AC22420N442422000
