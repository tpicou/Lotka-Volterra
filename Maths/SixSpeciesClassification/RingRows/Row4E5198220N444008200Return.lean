import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.RingRows.Row4E5198220N444008200

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x100028000c000000,0xba0aaaaa0000f5050000ff0f00ff00ff00ff00ff0b000f0003000f0032000200330003004505555555055555,0xffffffff45555555ffff0a0affff0000ff00ff00ff00ff00f0f5f0f0fcfff0f0ccdffcffccfffcffbaaaaaaaaaaaaaaa⟩,
    ⟨0x102008200c000000,0xbaaaaaaa0000f5f50000ffff00ff000f00ff000f0b0a0f0f03000f0f32000200330003004555555555555555,0xffffffff45555555ffff0a0affff0000ff00ff30ff00ff30f0f5f0f0fcfff0f0ccdffcffccfffcffbaaaaaaaaaaaaaaa⟩,
    ⟨0x1400280000000000,0xbf0faaaa0000f5050000ff0f00ff00ff00ff00ff0b000f0000000f0033000200000000004505555555055555,0xffffffff00000000ffff0a0affff0000ff00ff00ff00ff00f4f5f0f0f0fff0f0ccdffcffccfffcffbaaaaaaaaaaaaaaa⟩,
    ⟨0x1420082000000000,0xbfafaaaa0000f5f50000ffff00ff000f00ff000f0b0a0f0f00000f0f33000200000000004555555555555555,0xffffffff00000000ffff0a0affff0000ff00ff30ff00ff30f4f5f0f0f0fff0f0ccdffcffccfffcffbaaaaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x4e5198220 0x444008200 records
  (include_str "../../../research/six-species-classification/ring-rows/4e5198220-444008200/cover.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/4e5198220-444008200/cover.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/4e5198220-444008200/cover.rules")

end Maths.SixSpeciesClassification.RingRows.Row4E5198220N444008200
