import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row56C198220N440018200

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1400280000000000,0xbfffaaaa0000dfff0000ffff00ff00ff000f00ff0f0002000000000023003300030033005000555555555555,0xffffffff00000000ffff2000ffff0000ff00ff00ff00ff00f0f0fcfff0f0fcffdcffccffccffccffafafaaaaaaaaaaaa⟩,
    ⟨0x400280030000000,0xafafaaaa0000dfff0000ffff00af00ff00ff00ff0f0002000f00000023003300030033005000555555555555,0xffffffff50005555ffff2000ffff0000ff00ff00ff00ff00f0f0fcfff0f0fcffccffccfffcffccffafafaaaaaaaaaaaa⟩,
    ⟨0x420280000300000,0xafafaaaa0000dfff0000ffff00af00ff000f00ff0f0f02000f0f000023003300030033005050555555555555,0xffffffff00505555ffff2000ffff0000ff00ff00ff30ff00f0f0fcfff0f0fcffccffccfffcffccffafafaaaaaaaaaaaa⟩,
    ⟨0x430280000000000,0xbfffaaaa0000dfff0000ffff00af00ff000f00ff0f0f02000000000023003300030033005050555555555555,0xffffffff00000000ffff2000ffff0000ff10ff00ff00ff00f0f0fcfff0f0fcffdcffccffccffccffafafaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x56c198220 0x440018200 records
  (include_str "../../../research/six-species-classification/condensed-returns/56c198220-440018200/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/56c198220-440018200/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/56c198220-440018200/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row56C198220N440018200
