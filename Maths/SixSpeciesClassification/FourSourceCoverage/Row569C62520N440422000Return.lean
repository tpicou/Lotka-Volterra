import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row569C62520N440422000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x114000a00000000,0xbf3f002a0000fdfd0000ffff00fd000000ff00000a0f000a0000000033033333333333335111005555550055,0xffffffff00000000ffff0002ffff0000ff02ffffff00fffff1f0f1f1f3f3f3f3ccfcccccccccccccaaaeaaaaaaaaaaaa⟩,
    ⟨0x116000000000000,0xbf3f00000000ffff0000ffff00fd000000ff00000a0f00000000000033033333333333335111000055550000,0xffffffff00000000ffff0000ffff0000ff02ffffff00fffff1f0f1f1f3f3f3f3ccfcccccccccccccaaaeaaaaaaaaaaaa⟩,
    ⟨0x14000a03000000,0xaa3f002a0000fdfd0000ffff00fd000000ff00000a0f000a0000000033033333333333335111005555550055,0xffffffff01000505ffff0002ffff0000ff02ffffff00fffff1f0f1f1f3f3f3f3ccfcccccccccccccaaaeaaaaaaaaaaaa⟩,
    ⟨0x16000003000000,0xaa3f00000000ffff0000ffff00fd000000ff00000a0f00000000000033033333333333335111000055550000,0xffffffff01000505ffff0000ffff0000ff02ffffff00fffff1f0f1f1f3f3f3f3ccfcccccccccccccaaaeaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x569c62520 0x440422000 records
  (include_str "../../../research/six-species-classification/four-gain/569c62520-440422000/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/569c62520-440422000/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/569c62520-440422000/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row569C62520N440422000
