import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.RingRows.Row789528C10N780408010

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x1008440000a00000,0xdccccccc0000f0ff0000f0ff00df00cf005f000f0f030f030f0f0f0f23333333333333335055000050550000,0xffffffff23333333ffff0400ffff0000ff00ff00ff20fff0f0fcf0fcf0f0f0f0dcccccccccccccccaeaaffffaaaaffff⟩,
    ⟨0x1028440000000000,0xdcfcccfc0000f0ff000000ff00df00cf000f000f0f030f030f0f0f0f23333333333333335055000000550000,0xffffffff00000000ffff0400ffff0000ff20ff30ff00ff00f0fcf0fcf0f0f0f0dcccccccccccccccaeaaffffaaaaffff⟩,
    ⟨0x1408000000a00000,0xdccc0ccc0000fcff0000f0ff00dd0000005d00000d0300030d0f000f23333333333333335055000050550000,0xffffffff23333333ffff0000ffff0000ff00ff00ff20fff0f0fcf0fcf0f0f0f0dcccccccccccccccaeaaffffaaaaffff⟩,
    ⟨0x1428000000000000,0xdcfc0cfc0000fcff000000ff00dd0000000d00000d0300030d0f000f23333333333333335055000000550000,0xffffffff00000000ffff0000ffff0000ff20ff30ff00ff00f0fcf0fcf0f0f0f0dcccccccccccccccaeaaffffaaaaffff⟩ ]

condensed_return_refutation covered 0x789528c10 0x780408010 records
  (include_str "../../../research/six-species-classification/ring-rows/789528c10-780408010/cover.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/789528c10-780408010/cover.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/789528c10-780408010/cover.rules")

end Maths.SixSpeciesClassification.RingRows.Row789528C10N780408010
