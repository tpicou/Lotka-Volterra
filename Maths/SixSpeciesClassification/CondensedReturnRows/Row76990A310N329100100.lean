import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row76990A310N329100100

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x100000c020800000,0xf055f0ff0000b0aa0000aaaa00b0003000f000f00f0f0f0f0a0f000f30303030003000304055505555555555,0xffffffff00aa0000ffff4555ffff5555ff00ffcfff00ff00f0f0f0f0f0f0f0f0cfcfcfcfffcfffcfbaaaaaaaaaaaaaaa⟩,
    ⟨0x1040000020800000,0xf055f0ff0000b0ff0000aaaa00b0000000f000f00f0f00000a0f000f30300000003000304055505555555555,0xffffffff00aa0000ffff0000ffff0000ff45ff00ff00ff00f0f0f0f0f0f0f0f0cfcfcfcfffcfffcfbaaaaaaaaaaaaaaa⟩,
    ⟨0x120000c002800000,0xf355f3ff0000b2aa0000aaaa00b2003000f300f30f0f0f0f000f000f30303030003000304155515555555555,0xffffffff00aa0000ffff4555ffff5555ff00ffcfff00ff00f0f0f0f0f3f0f3f0cfcfcfcfffcfffcfbaaaaaaaaaaaaaaa⟩,
    ⟨0x1240000002800000,0xf355f3ff0000b2ff0000aaaa00b2000000f300f30f0f0000000f000f30300000003000304155515555555555,0xffffffff00aa0000ffff0000ffff0000ff45ff00ff00ff00f0f0f0f0f3f0f3f0cfcfcfcfffcfffcfbaaaaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x76990a310 0x329100100 records
  (include_str "../../../research/six-species-classification/condensed-returns/76990a310-329100100/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/76990a310-329100100/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/76990a310-329100100/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row76990A310N329100100
