import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row7A69A1104N3A6000004

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x10054000002020,0xff50ff500000ff500000000000ff003f00ff00ff0c030c0f0f0f0f0f23001333333333334010005050505050,0xffffffff0000002fffff002fffffffffff00ff40ff00ff00f0f0f1f0f0f0f0f0ccdcccccccccccccafafbfafafafafaf⟩,
    ⟨0x10056000000000,0xfff0fff00000ff500000000000ff003f00ff00ff0c030c0f0f0f0f0f23001333333333334010005050505050,0xffffffff00000000ffff002fffffffffff00ff40ff00ff00f0f0f1f0f0f0f0f0ccdcccccccccccccafafbfafafafafaf⟩,
    ⟨0x10104000002020,0xf050f0500000f0500000000000ff003f00ff00ff0c030f0f0f0f0f0f23001333333333334010005050505050,0xffffffff0000002fffff002fffffffffff00ff40ff00ff00f0f0f0f0f0f0f0f0ccdcccccccccccccafafbfafafafafaf⟩,
    ⟨0x10106000000000,0xf0f0f0f00000f0500000000000ff003f00ff00ff0c030f0f0f0f0f0f23001333333333334010005050505050,0xffffffff00000000ffff002fffffffffff00ff40ff00ff00f0f0f0f0f0f0f0f0ccdcccccccccccccafafbfafafafafaf⟩ ]

condensed_return_refutation covered 0x7a69a1104 0x3a6000004 records
  (include_str "../../../research/six-species-classification/four-gain/7a69a1104-3a6000004/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/7a69a1104-3a6000004/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/7a69a1104-3a6000004/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row7A69A1104N3A6000004
