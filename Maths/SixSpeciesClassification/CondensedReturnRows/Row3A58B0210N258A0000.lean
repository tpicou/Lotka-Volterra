import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row3A58B0210N258A0000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x120000000800c000,0xbfff0fff0000bafa0000aaaa00df00cf00cc00cc0f0f0f0f05050f0f30330033333333334505555555555555,0xffffffff0000c000ffff4505ffff5555ff00ff00ff00ff00f0f0f0f0fafaf0f0ceccccccccccccccbafaaaaaaaaaaaaa⟩,
    ⟨0x1200000048000000,0xbfff0f0f0000bafa0000fafa00df000f00cc00cc0f0f0f0f05050f0f30330003333333334505555555555555,0xffffffff40000000ffff0000ffff0000ff00ff00ff00ff00f0f0f0f0fafaf0f0ceccccccccccccccbafaaaaaaaaaaaaa⟩,
    ⟨0x25000000800c000,0xbfff3fff0000bafa0000aaaa00cf00cf00cc00cc0f0f0f0f05050f0f30330033333333334505555555555555,0xffffffff0000c000ffff4505ffff5555ff10ff00ff33ff33f0f0f0f0fafaf0f0ceccccccccccccccbafaaaaaaaaaaaaa⟩,
    ⟨0x250000048000000,0xbfff0f0f0000bafa0000fafa00cf000f00cc00cc0f0f0f0f05050f0f30330003333333334505555555555555,0xffffffff40000000ffff0000ffff0000ff10ff00ff33ff33f0f0f0f0fafaf0f0ceccccccccccccccbafaaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x3a58b0210 0x258a0000 records
  (include_str "../../../research/six-species-classification/condensed-returns/3a58b0210-258a0000/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/3a58b0210-258a0000/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/3a58b0210-258a0000/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row3A58B0210N258A0000
