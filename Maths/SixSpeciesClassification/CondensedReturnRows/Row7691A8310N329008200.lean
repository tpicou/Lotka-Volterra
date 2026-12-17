import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row7691A8310N329008200

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x10000c0028000000,0xf505ff0f0000ba0a0000aaaa00ff00ff00ff00ff0b0003000f000f0033003300030003004505550555555555,0xffffffff0a0a0000ffff4555ffff5555ff00ff00ff00ff00f0f5fcfff0f0f0f0ccffccffecffccffbaaaaaaaaaaaaaaa⟩,
    ⟨0x10200c0008200000,0xf535ff3f0000ba2a0000aaaa00ff00ff000f000f0b0203000f030f0333003300030003004515551555555555,0xffffffff0a0a0000ffff4555ffff5555ff00ff00ff20ff00f0f5fcfff0f0f0f0ccffccffecffccffbaaaaaaaaaaaaaaa⟩,
    ⟨0x1400000028000000,0xf505ff0f0000bf0f0000aaaa00ff000000ff00ff0b0000000f000f0033000000030003004505550555555555,0xffffffff0a0a0000ffff0000ffff0000ff00ff00ff00ff00f4f5f0fff0f0f0f0ccffccffecffccffbaaaaaaaaaaaaaaa⟩,
    ⟨0x1420000008200000,0xf535ff3f0000bf2f0000aaaa00ff0000000f000f0b0200000f030f0333000000030003004515551555555555,0xffffffff0a0a0000ffff0000ffff0000ff00ff00ff20ff00f4f5f0fff0f0f0f0ccffccffecffccffbaaaaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x7691a8310 0x329008200 records
  (include_str "../../../research/six-species-classification/condensed-returns/7691a8310-329008200/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/7691a8310-329008200/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/7691a8310-329008200/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row7691A8310N329008200
