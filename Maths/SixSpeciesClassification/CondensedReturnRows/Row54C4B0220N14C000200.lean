import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row54C4B0220N14C000200

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1200480000000000,0xbafafafa0000f2000000000000ff00ff000f00ff0d0f0f0f0f0f0f0f23003300030033005505050555555555,0xffffffff00000000ffff0c0fffff0c0fff00ff00ff00ff00f2f0f0f0f0f0f0f0dcffccffccffccffaaaafafaaaaaaaaa⟩,
    ⟨0x200480030000000,0xaaaafafa0000f2000000f00000af00ff00ff00ff0d0f0f0f0f0f0f0f23003300030033005505050555555555,0xffffffff55050505ffff0c0fffff0c0fff00ff00ff00ff00f2f0f0f0f0f0f0f0ccffccfffcffccffaaaafafaaaaaaaaa⟩,
    ⟨0x220480000300000,0xaaaafafa0000f2f00000f0f000af00ff000f00ff0d0f0f0f0f0f0f0f23003300030033005555050555555555,0xffffffff05550505ffff0c0fffff0c0fff00ff00ff30ff00f2f0f0f0f0f0f0f0ccffccfffcffccffaaaafafaaaaaaaaa⟩,
    ⟨0x230480000000000,0xbafafafa0000f2f00000000000af00ff000f00ff0d0f0f0f0f0f0f0f23003300030033005555050555555555,0xffffffff00000000ffff0c0fffff0c0fff10ff00ff00ff00f2f0f0f0f0f0f0f0dcffccffccffccffaaaafafaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x54c4b0220 0x14c000200 records
  (include_str "../../../research/six-species-classification/condensed-returns/54c4b0220-14c000200/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/54c4b0220-14c000200/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/54c4b0220-14c000200/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row54C4B0220N14C000200
