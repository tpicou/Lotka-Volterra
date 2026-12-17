import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row76D198320N74C008200

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x100028000c000000,0xba0aaaaa0000f5050000ff0f00ff00af00ff000f0b000f0003000f0033000300330003004505555555055555,0xffffffff45555555ffff0a0affff0000ff00ff00ff00ff00f0f0f0f0fcfff0f0ccffecffccffccffbaaaaaaaaaaaaaaa⟩,
    ⟨0x102008200c000000,0xba2aaaaa0000f5350000ff3f00ff000f00ff000f0b020f0303000f0333000300330003004515555555155555,0xffffffff45555555ffff0a0affff0000ff00ff20ff00ff00f0f0f0f0fcfff0f0ccffecffccffccffbaaaaaaaaaaaaaaa⟩,
    ⟨0x1400280000000000,0xbf0faaaa0000f5050000ff0f00ff00af0000000f0b000f0000000f0033000300000003004505555555055555,0xffffffff00000000ffff0a0affff0000ff00ff00ff00ff00f4f5f0f0f0f0f0f0ccffecffccffccffbaaaaaaaaaaaaaaa⟩,
    ⟨0x1420082000000000,0xbf2faaaa0000f5350000ff3f00ff000f0000000f0b020f0300000f0333000300000003004515555555155555,0xffffffff00000000ffff0a0affff0000ff00ff20ff00ff00f4f5f0f0f0f0f0f0ccffecffccffccffbaaaaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x76d198320 0x74c008200 records
  (include_str "../../../research/six-species-classification/condensed-returns/76d198320-74c008200/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/76d198320-74c008200/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/76d198320-74c008200/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row76D198320N74C008200
