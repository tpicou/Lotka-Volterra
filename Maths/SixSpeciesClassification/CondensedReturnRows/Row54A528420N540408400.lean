import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row54A528420N540408400

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1008220000c00000,0xbaaaaaaa0000f0ff0000f0ff00bf00af003f000f0f050f050f0f0f0f30330000303300004555555555555555,0xffffffff45555555ffff0200ffff0000ff00ff50ffc0fff0f0faf0faf0f0f0f0ceccffffccccffffbaaaaaaaaaaaaaaa⟩,
    ⟨0x1048220000000000,0xbafaaafa0000f0ff0000f0ff00bf00af000f000f0f050f050f0f0f0f30330000303300004555555555555555,0xffffffff00000000ffff0200ffff0000ff40ff50ff00fff0f0faf0faf0f0f0f0ceccffffccccffffbaaaaaaaaaaaaaaa⟩,
    ⟨0x1208000000c00000,0xbaaa0aaa0000ffff0000ffff00bf0000003f00000f0500050f0f000f30330000303300004555555555555555,0xffffffff45555555ffff0000ffff0000ff00ff50ffc0fff0f0faf0faf0f0f0f0ceccffffccccffffbaaaaaaaaaaaaaaa⟩,
    ⟨0x1248000000000000,0xbafa0afa0000ffff0000ffff00bf0000000f00000f0500050f0f000f30330000303300004555555555555555,0xffffffff00000000ffff0000ffff0000ff40ff50ff00fff0f0faf0faf0f0f0f0ceccffffccccffffbaaaaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x54a528420 0x540408400 records
  (include_str "../../../research/six-species-classification/condensed-returns/54a528420-540408400/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/54a528420-540408400/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/54a528420-540408400/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row54A528420N540408400
