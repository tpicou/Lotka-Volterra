import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row5EA520420N122500020

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x110000a00440000,0xf3f3ffff0000dddd0000cccc00dd000000cc00000a0f0a0a0f0f0f0f23033333333333335151555500000000,0xffffffff00040000ffff0002ffff0033ff02ffffff33fffff1f0f0f0f0f0f0f0ccdcccccccccccccaaaeaaaaffffffff⟩,
    ⟨0x112000000440000,0xf3f3ffff0000ffff0000cccc00dd000000cc00000a0f00000f0f0f0f23033333333333335151555500000000,0xffffffff00040000ffff0000ffff0000ff02ffffff33fffff1f0f0f0f0f0f0f0ccdcccccccccccccaaaeaaaaffffffff⟩,
    ⟨0x114000a00000000,0xffffffff0000dddd0000000000dd0000000000000a0f0a0a0f0f0f0f23033333000000005151555500000000,0xffffffff00000000ffff0002ffff0033ff02ffffff33fffff1f0f0f0f0f0f0f0ccdcccccccccccccaaaeaaaaffffffff⟩,
    ⟨0x116000000000000,0xffffffff0000ffff0000000000dd0000000000000a0f00000f0f0f0f23033333000000005151555500000000,0xffffffff00000000ffff0000ffff0000ff02ffffff33fffff1f0f0f0f0f0f0f0ccdcccccccccccccaaaeaaaaffffffff⟩ ]

condensed_return_refutation covered 0x5ea520420 0x122500020 records
  (include_str "../../../research/six-species-classification/four-gain/5ea520420-122500020/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/5ea520420-122500020/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/5ea520420-122500020/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row5EA520420N122500020
