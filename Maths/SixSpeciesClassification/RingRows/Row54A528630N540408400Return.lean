import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.RingRows.Row54A528630N540408400

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x1008220000c00000,0xbaaa2aaa0000f0ff0000f0ff00bf0023003f00030f0503050f0f030f30330000303300004555555555555555,0xffffffff45555555ffff0200ffff0000ff00ff50ff40fff0f0faf0faf0f0f0f0ceccffffccccffffbaaaaaaaaaaaaaaa⟩,
    ⟨0x1048220000000000,0xbafa2afa0000f0ff0000f0ff00bb0023000f00030b0503050f0f030f30330000303300004555555555555555,0xffffffff00000000ffff0200ffff0000ff40ff50ff00fff0f0faf0faf0f0f0f0ceccffffccccffffbaaaaaaaaaaaaaaa⟩,
    ⟨0x1208000000c00000,0xbaaa0aaa0000faff0000faff00bb0000003b00000b0500050b0f000f30330000303300004555555555555555,0xffffffff45555555ffff0000ffff0000ff00ff50ff40fff0f0faf0faf0f0f0f0ceccffffccccffffbaaaaaaaaaaaaaaa⟩,
    ⟨0x1248000000000000,0xbafa0afa0000faff0000faff00bb0000000b00000b0500050b0f000f30330000303300004555555555555555,0xffffffff00000000ffff0000ffff0000ff40ff50ff00fff0f0faf0faf0f0f0f0ceccffffccccffffbaaaaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x54a528630 0x540408400 records
  (include_str "../../../research/six-species-classification/ring-rows/54a528630-540408400/cover.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/54a528630-540408400/cover.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/54a528630-540408400/cover.rules")

end Maths.SixSpeciesClassification.RingRows.Row54A528630N540408400
