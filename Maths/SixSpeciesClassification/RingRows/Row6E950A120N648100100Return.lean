import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.RingRows.Row6E950A120N648100100

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x1000208000c00000,0xb0aaaaaa0000f0550000f0ff00b000f0003000f00f0f0a0f0f0f000f30200020303000304055555550555555,0xffffffff45555555ffff00aaffff0000ff00ff00ffcfff00f0f0f0f0f0f0f0f0cdcfffcfcfcfffcfbaaaaaaaaaaaaaaa⟩,
    ⟨0x1040208000000000,0xb0ffaaaa0000f0550000f0ff00b000f0000000f00f0f0a0f000f000f30300020000000004055555550555555,0xffffffff00000000ffff00aaffff0000ff45ff00ff00ff00f0f0f0f0f0f0f0f0cdcfffcfcfcfffcfbaaaaaaaaaaaaaaa⟩,
    ⟨0x1200028000c00000,0xbaaaaaaa0000ff550000ffff00ba00ff003000ff0f0f000f0f0f000f30200020303000304555555555555555,0xffffffff45555555ffff00aaffff0000ff00ff00ffcfff00f0f0f3f0f0f0f3f0cdcfffcfcfcfffcfbaaaaaaaaaaaaaaa⟩,
    ⟨0x1240028000000000,0xbaffaaaa0000ff550000ffff00ba00ff000000ff0f0f000f000f000f30300020000000004555555555555555,0xffffffff00000000ffff00aaffff0000ff45ff00ff00ff00f0f0f3f0f0f0f3f0cdcfffcfcfcfffcfbaaaaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x6e950a120 0x648100100 records
  (include_str "../../../research/six-species-classification/ring-rows/6e950a120-648100100/cover.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/6e950a120-648100100/cover.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/6e950a120-648100100/cover.rules")

end Maths.SixSpeciesClassification.RingRows.Row6E950A120N648100100
