import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row5A95A0810NA14A0000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x1040030000a0000,0xddddffff0000afaf0000aaaa00af000000aa0000090d000f0000000020330030333333335511555555555555,0xffffffff00020000ffff0010ffff0055ff10ffffff55fffff0f2f0f0f5ffffffcdccccccccccccccaaaeaaaaaaaaaaaa⟩,
    ⟨0x106003000000000,0xdfffffff0000afaf0000000000af000000000000090d000f0000000020330030333333335511555555555555,0xffffffff00000000ffff0010ffff0055ff10ffffff55fffff0f2f0f0f5ffffffcdccccccccccccccaaaeaaaaaaaaaaaa⟩,
    ⟨0x1140000000a0000,0xddddffff0000ffff0000aaaa00af000000aa0000090d000f0000000020330000333333335511555555555555,0xffffffff00020000ffff0000ffff0000ff10ffffff55fffff0f2f0f0f5ffffffcdccccccccccccccaaaeaaaaaaaaaaaa⟩,
    ⟨0x116000000000000,0xdfffffff0000ffff0000000000af000000000000090d000f0000000020330000333333335511555555555555,0xffffffff00000000ffff0000ffff0000ff10ffffff55fffff0f2f0f0f5ffffffcdccccccccccccccaaaeaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x5a95a0810 0xa14a0000 records
  (include_str "../../../research/six-species-classification/four-gain/5a95a0810-a14a0000/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/5a95a0810-a14a0000/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/5a95a0810-a14a0000/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row5A95A0810NA14A0000
