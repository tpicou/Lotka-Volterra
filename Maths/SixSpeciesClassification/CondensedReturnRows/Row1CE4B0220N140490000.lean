import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row1CE4B0220N140490000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x120008000000c000,0xbafaaaaa0000bfff00003fff00db008800cf00cc0f0f05050f0f0f0f30322222003333334505555555555555,0xffffffff45055555ffff0000ffffc000ff00ff00ff00ff00f0f0fafaf0f0f0f0cfcccccccfccccccbafaaaaaaaaaaaaa⟩,
    ⟨0x1200480000000000,0xbafafafa0000bfff00000f0f00db00c8000300000f0f05050f0f0f0f30323232000000004505555555555555,0xffffffff00000000ffff4000ffff0000ff00ff00ff00ff00f0f0fafaf0f0f0f0cfcccccccfccccccbafaaaaaaaaaaaaa⟩,
    ⟨0x25008000000c000,0xbafaaaaa0000bfff00003fff00cb008800cf00cc0f0f05050f0f0f0f30322222303333334505555555555555,0xffffffff45055555ffff0000ffffc000ff30ff33ff30ff33f0f0fafaf0f0f0f0cfcccccccfccccccbafaaaaaaaaaaaaa⟩,
    ⟨0x250480000000000,0xbafafafa0000bfff00000f0f00cb00c8000300000f0f05050f0f0f0f30323232000000004505555555555555,0xffffffff00000000ffff4000ffff0000ff30ff33ff30ff33f0f0fafaf0f0f0f0cfcccccccfccccccbafaaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x1ce4b0220 0x140490000 records
  (include_str "../../../research/six-species-classification/condensed-returns/1ce4b0220-140490000/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/1ce4b0220-140490000/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/1ce4b0220-140490000/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row1CE4B0220N140490000
