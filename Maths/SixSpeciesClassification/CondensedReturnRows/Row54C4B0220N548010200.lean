import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row54C4B0220N548010200

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x102208000000c000,0xbaaaaaaa0000bfaf00003f0f00f000ff00f000ff0f0f05050f0f0f0f30003300300033004555555555555555,0xffffffff45555555ffff0000ffffc0f0ff03ff00ff03ff00f0f0fafaf0f0f0f0cfffccffcfffccffbaaaaaaaaaaaaaaa⟩,
    ⟨0x1022480000000000,0xbaaafafa0000bfaf00000f0f00f000ff000000ff0f0f05050f0f0f0f30003300000033004555555555555555,0xffffffff00000000ffff4050ffff0000ff03ff00ff03ff00f0f0fafaf0f0f0f0cfffccffcfffccffbaaaaaaaaaaaaaaa⟩,
    ⟨0x120008000000c000,0xba0aaaaa0000bf0000003f0000fa00ff00f000ff0f0005050f000f0f30003300300033004555555555555555,0xffffffff45555555ffff0000ffffc0f0ff00ff00ff00ff00f0f0fafaf0f0f0f0cfffccffcfffccffbaaaaaaaaaaaaaaa⟩,
    ⟨0x1200480000000000,0xba0afafa0000bf0000000f0000fa00ff000000ff0f0005050f000f0f30003300000033004555555555555555,0xffffffff00000000ffff4050ffff0000ff00ff00ff00ff00f0f0fafaf0f0f0f0cfffccffcfffccffbaaaaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x54c4b0220 0x548010200 records
  (include_str "../../../research/six-species-classification/condensed-returns/54c4b0220-548010200/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/54c4b0220-548010200/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/54c4b0220-548010200/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row54C4B0220N548010200
