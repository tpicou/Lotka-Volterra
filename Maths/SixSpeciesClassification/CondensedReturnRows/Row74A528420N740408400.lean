import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row74A528420N740408400

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1008220000c00000,0xbaaaaaaa0000f0ff0000f0ff00bf00af003f000f0f050f050f0f0f0f30330000303300004555555555555555,0xffffffff45555555ffff0200ffff0000ff00ff00ffc0fff0f0faf0faf0f0f0f0ceccffffccccffffbaaaaaaaaaaaaaaa⟩,
    ⟨0x1048220000000000,0xbafaaafa0000f0ff000000ff00bf00af000f000f0f050f050f0f0f0f30330000003300004555555555555555,0xffffffff00000000ffff0200ffff0000ff40ff50ff00ff00f0faf0faf0f0f0f0ceccffffccccffffbaaaaaaaaaaaaaaa⟩,
    ⟨0x1208000000c00000,0xbaaa0aaa0000faff0000f0ff00bf0000003f00000f0500050f0f000f30330000303300004555555555555555,0xffffffff45555555ffff0000ffff0000ff00ff00ffc0fff0f0faf0faf0f0f0f0ceccffffccccffffbaaaaaaaaaaaaaaa⟩,
    ⟨0x1248000000000000,0xbafa0afa0000faff000000ff00bf0000000f00000f0500050f0f000f30330000003300004555555555555555,0xffffffff00000000ffff0000ffff0000ff40ff50ff00ff00f0faf0faf0f0f0f0ceccffffccccffffbaaaaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x74a528420 0x740408400 records
  (include_str "../../../research/six-species-classification/condensed-returns/74a528420-740408400/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/74a528420-740408400/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/74a528420-740408400/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row74A528420N740408400
