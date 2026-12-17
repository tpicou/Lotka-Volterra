import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.RingRows.Row3058B0A10N305000200

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x1200000048000000,0xf300f3000000bafa0000fafa00ff000f00ff00ff0d0f0f0f0f0f0f0f23000300330033005505555505055555,0xffffffff0c0f0c0fffff0000ffff0000ff00ff00ff00ff00f2f0f0f0f0f0f0f0dcfffcffccffccffaaaaaaaafafaaaaa⟩,
    ⟨0x200300048000000,0xf300f3000000aaaa0000fafa00af00ff00ff00ff0d0f0f0f0f0f0f0f23000300330033005505555505055555,0xffffffff0c0f0c0fffff1505ffff0505ff00ff00ff00ff00f2f0f0f0f0f0f0f0dcfffcffccffccffaaaaaaaafafaaaaa⟩,
    ⟨0x220003048000000,0xf330f3300000aaaa0000fafa00af000f00ff00ff0d0f0f0f0f0f0f0f23000300330033005515555505055555,0xffffffff0c0f0c0fffff0515ffff0505ff10ff30ff00ff00f2f0f0f0f0f0f0f0dcfffcffccffccffaaaaaaaafafaaaaa⟩,
    ⟨0x230000048000000,0xf330f3300000bafa0000fafa00af000f00ff00ff0d0f0f0f0f0f0f0f23000300330033005515555505055555,0xffffffff0c0f0c0fffff0000ffff0000ff10ff30ff00ff00f2f0f0f0f0f0f0f0dcfffcffccffccffaaaaaaaafafaaaaa⟩ ]

condensed_return_refutation covered 0x3058b0a10 0x305000200 records
  (include_str "../../../research/six-species-classification/ring-rows/3058b0a10-305000200/cover.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/3058b0a10-305000200/cover.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/3058b0a10-305000200/cover.rules")

end Maths.SixSpeciesClassification.RingRows.Row3058B0A10N305000200
