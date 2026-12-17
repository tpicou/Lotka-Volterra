import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row7058B0A10N700010210

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1200000048000000,0xf30003000000ff0f0000ffff00ff00ff00ff00ff0d0f00000f0f000023003300330033005505000005050000,0xffffffff0c0f0c0fffff0000ffff0000ff00ff00ff00ff00f2f0f3f0f0f0f0f0dcffccffccffccffaaaafffffafaffff⟩,
    ⟨0x1200400008004000,0xf300f3000000ff0f00000f0f00ff00ff00ff00ff0d0f0c0f0f0f0f0f23003300330033005505000005050000,0xffffffff0c0f0c0fffff0000ffff5050ff00ff00ff00ff00f2f0f3f0f0f0f0f0dcffccffccffccffaaaafffffafaffff⟩,
    ⟨0x230000048000000,0xf33003000000ff3f0000ffff00af00ff00ff00ff0d0f00000f0f000023003300330033005515000005050000,0xffffffff0c0f0c0fffff0000ffff0000ff10ff00ff00ff00f2f0f3f0f0f0f0f0dcffccffccffccffaaaafffffafaffff⟩,
    ⟨0x230400008004000,0xf330f3300000ff3f00000f0f00af00ff00ff00ff0d0f0c0f0f0f0f0f23003300330033005515000005050000,0xffffffff0c0f0c0fffff0000ffff5050ff10ff00ff00ff00f2f0f3f0f0f0f0f0dcffccffccffccffaaaafffffafaffff⟩ ]

condensed_return_refutation covered 0x7058b0a10 0x700010210 records
  (include_str "../../../research/six-species-classification/condensed-returns/7058b0a10-700010210/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/7058b0a10-700010210/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/7058b0a10-700010210/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row7058B0A10N700010210
