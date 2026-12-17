import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row766910420N64800400

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x106000000300000,0xafafffff0000ffff000000f000af00ff0000000009050f0f000f000f20330000003000005511000055555555,0xffffffff00100000ffff0000ffff0000ff10ff00fffffffff0f2f0f0f0f0f0f0cdccffffcfcfffffaaaeaaffaaaaaaaa⟩,
    ⟨0x116000000000000,0xffffffff0000ffff0000000000af00ff0000000009050f0f0000000020330000000000005511000055555555,0xffffffff00000000ffff0000ffff0000ff10ff00fffffffff0f2f0f0f0f0f0f0cdccffffcfcfffffaaaeaaffaaaaaaaa⟩,
    ⟨0x16110000000000,0xffffffff0000f0ff0000000000af00ff0000000009050f0f0000000020330000000000005511550055555555,0xffffffff00000000ffff0100ffff0303ff10ff00fffffffff0f2f0f0f0f0f0f0cdccffffcfcfffffaaaeaaffaaaaaaaa⟩,
    ⟨0x6110000300000,0xafafffff0000f0ff000000f000af00ff0000000009050f0f000f000f20330000003000005511550055555555,0xffffffff00100000ffff0100ffff0303ff10ff00fffffffff0f2f0f0f0f0f0f0cdccffffcfcfffffaaaeaaffaaaaaaaa⟩ ]

condensed_return_refutation covered 0x766910420 0x64800400 records
  (include_str "../../../research/six-species-classification/four-gain/766910420-64800400/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/766910420-64800400/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/766910420-64800400/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row766910420N64800400
