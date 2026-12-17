import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row7058B0A10N200030210

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1022000048000000,0xbf23ff330000ff330000ffff00f0000000ff00ff0f0300000505000030000000330033004511000055550000,0xffffffff40500000ffff0000ffff0000ff03ff03ff00ff00f0f0f0f0fafaffffcfffcfffccffccffbaaaffffaaaaffff⟩,
    ⟨0x1200000048000000,0xbf00ff000000ff000000ffff00ff000f00ff00ff0f0000000505000030000000330033004500000055550000,0xffffffff40500000ffff0000ffff0000ff00ff00ff00ff00f0f0f0f0fafaffffcfffcfffccffccffbaaaffffaaaaffff⟩,
    ⟨0x200500048000000,0xbf00ff000000cf000000ffff00ff00ff00ff00ff0f000f000505000030003000330033004500000055550000,0xffffffff40500000ffff1000ffff0000ff00ff00ff00ff00f0f0f0f0fafaffffcfffcfffccffccffbaaaffffaaaaffff⟩,
    ⟨0x22500048000000,0xbf23ff330000cf330000ffff00f000f000ff00ff0f030f030505000030003000330033004511000055550000,0xffffffff40500000ffff1000ffff0000ff03ff03ff00ff00f0f0f0f0fafaffffcfffcfffccffccffbaaaffffaaaaffff⟩ ]

condensed_return_refutation covered 0x7058b0a10 0x200030210 records
  (include_str "../../../research/six-species-classification/condensed-returns/7058b0a10-200030210/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/7058b0a10-200030210/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/7058b0a10-200030210/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row7058B0A10N200030210
