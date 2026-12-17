import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.Hybrid.Point899Rows
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def records : List CondensedReturns.Record :=
  [ ⟨0x1100006004004000,0xff00aeee0000df000000ff0000df00df00ff00ff0f000e0e00000c0030333333333333335011511155555555,0xffffffff00115111ffff20ffffff00ffff00ff20ff00ff00f0f1f0f1fffff0ffcdccccccccccccccafaaaeeeaaaaaaaa⟩,
    ⟨0x1100006008004000,0xff00aeee0000df000000ff0000df00df00ff00ff0f000e0e00000c0030333333333333335011511155555555,0xffffffff00115111ffff20ffffff00ffff00ff20ff00ff00f0f1f0f1fffff0ffcdccccccccccccccafaaaeeeaaaaaaaa⟩,
    ⟨0x110000600800c000,0xff00aeee0000df000000ff0000df00df00ff00ff0f000e0e00000c0030333333333333335011511155555555,0xffffffff00115111ffff20ffffff00ffff00ff20ff00ff00f0f1f0f1fffff0ffcdccccccccccccccafaaaeeeaaaaaaaa⟩,
    ⟨0x110000600c004000,0xff00aeee0000df000000ff0000df00df00ff00ff0f000e0e00000c0030333333333333335011511155555555,0xffffffff00115111ffff20ffffff00ffff00ff20ff00ff00f0f1f0f1fffff0ffcdccccccccccccccafaaaeeeaaaaaaaa⟩ ]

condensed_return_refutation covered 0x1ec50aa20 0xc800a000 records
  (include_str "../../../research/six-species-classification/joint30/1ec50aa20-c800a000/cover.cnf")
  (include_str "../../../research/six-species-classification/joint30/1ec50aa20-c800a000/cover.lrat")
  (include_str "../../../research/six-species-classification/joint30/1ec50aa20-c800a000/cover.rules")

end Maths.SixSpeciesClassification.Hybrid.Point899Rows
