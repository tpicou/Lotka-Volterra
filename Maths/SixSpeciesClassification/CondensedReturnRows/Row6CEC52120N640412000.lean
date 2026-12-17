import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row6CEC52120N640412000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x102000800000c000,0xbfaaaaaa0000bfff00000fff00ff005500ff00ff0d0b08080c0f0c0c33022222030333334055555555555555,0xffffffff40555555ffff0000ffffc000ff00ffaaff00ff00f0f0f0f0f0f0f0f0ccecccccccccccccbaaaaaaaaaaaaaaa⟩,
    ⟨0x1020408000000000,0xbfaaffaa0000bfff000000ff00ff005500ff00ff0d0b0c080003000033023322000000004055555555555555,0xffffffff00000000ffff4000ffff0000ff00ffaaff00ff00f0f0f0f0f0f0f0f0ccecccccccccccccbaaaaaaaaaaaaaaa⟩,
    ⟨0x52000800000c000,0xbfaaaaaa0000bfff00003fff00ff005500ff00ff0c0b08080c0f0c0c33022222030333334055555555555555,0xffffffff40555555ffff0000ffffc000ff00ffaaff00ff00f1f0f3f3f0f0f3f3ccecccccccccccccafaaaaaaaaaaaaaa⟩,
    ⟨0x520408000000000,0xbfaaffaa0000bfff000000ff00ff005500ff00ff0c0b0c080003000033023322000000004055555555555555,0xffffffff00000000ffff4000ffff0000ff00ffaaff00ff00f1f0f3f3f0f0f3f3ccecccccccccccccafaaaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x6cec52120 0x640412000 records
  (include_str "../../../research/six-species-classification/condensed-returns/6cec52120-640412000/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/6cec52120-640412000/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/6cec52120-640412000/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row6CEC52120N640412000
