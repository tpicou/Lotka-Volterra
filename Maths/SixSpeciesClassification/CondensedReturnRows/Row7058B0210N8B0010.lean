import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row7058B0210N8B0010

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1200000048000000,0xbfffffff0000ff0f0000ffff00df00ff00cc00cc0f0f00000505000030330033333333334505000055550000,0xffffffff40000000ffff0000ffff0000ff00ff00ff00ff00f0f0f0f0fafaffffcfcccfccccccccccbaaaffffaaaaffff⟩,
    ⟨0x200405048000000,0xbfffffff0000cf0f0000ffff00cf00cf00cc00cc0f0f0f0f0505000030333033333333334505000055550000,0xffffffff40000000ffff0050ffff0000ff00ff30ff33ff33f0f0f0f0fafaffffcfcccfccccccccccaafaffffaaaaffff⟩,
    ⟨0x200500048000000,0xbfffffff0000cf0f0000ffff00df00ff00cc00cc0f0f0f0f0505000030333033333333334505000055550000,0xffffffff40000000ffff1000ffff0000ff00ff00ff00ff00f0f0f0f0fafaffffcfcccfccccccccccbaaaffffaaaaffff⟩,
    ⟨0x250000048000000,0xbfffffff0000cfff0000ffff00cf00cf00cc00cc0f0f00000505000030330033333333334505000055550000,0xffffffff40000000ffff0000ffff0000ff30ff00ff33ff33f0f0f0f0fafaffffcfcccfccccccccccaafaffffaaaaffff⟩ ]

condensed_return_refutation covered 0x7058b0210 0x8b0010 records
  (include_str "../../../research/six-species-classification/condensed-returns/7058b0210-8b0010/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/7058b0210-8b0010/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/7058b0210-8b0010/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row7058B0210N8B0010
