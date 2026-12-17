import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row76C198220N74C008200

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x100028000c000000,0xba0aaaaa0000f5050000ff0f00ff00af00ff000f0b000f0003000f0033000300330003004555555555555555,0xffffffff45555555ffff0a0affff0000ff00ff00ff00ff00f0f0f0f0fcfff0f0ccffecffccffccffbaaaaaaaaaaaaaaa⟩,
    ⟨0x102008200c000000,0xbaaaaaaa0000f5f50000ffff00ff000f00ff000f0b0a0f0f03000f0f33000300330003004555555555555555,0xffffffff45555555ffff0a0affff0000ff00ff20ff00ff00f0f0f0f0fcfff0f0ccffecffccffccffbaaaaaaaaaaaaaaa⟩,
    ⟨0x1400280000000000,0xbf0faaaa0000f5050000ff0f00ff00af0000000f0b000f0000000f0033000300000003004555555555555555,0xffffffff00000000ffff0a0affff0000ff00ff00ff00ff00f4f5f0f0f0f0f0f0ccffecffccffccffbaaaaaaaaaaaaaaa⟩,
    ⟨0x1420082000000000,0xbfafaaaa0000f5f50000ffff00ff000f0000000f0b0a0f0f00000f0f33000300000003004555555555555555,0xffffffff00000000ffff0a0affff0000ff00ff20ff00ff00f4f5f0f0f0f0f0f0ccffecffccffccffbaaaaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x76c198220 0x74c008200 records
  (include_str "../../../research/six-species-classification/condensed-returns/76c198220-74c008200/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/76c198220-74c008200/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/76c198220-74c008200/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row76C198220N74C008200
