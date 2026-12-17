import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row38C452918N88012008

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x400080030008000,0x8ccccccc0000cc0000007f0000cc00cc00f000ff0c0000000f000c0c23333333233333334000440050005500,0xffffffff73333333ffff0000ffff80c0ff00ff00ff00ff00f0f0fffff0f0f3f3ccccccccdcccccccafffaaffafffaaff⟩,
    ⟨0x400080040008000,0x8ccccccc0000cc000000550000cc00cc00c000ff0c00000004000c0c33333333333333334000440040005500,0xffffffff73333333ffff0000ffff80c0ff00ff00ff00ff00f0f0fffff0f0f3f3ccccccccccccccccafffaaffafffaaff⟩,
    ⟨0x44080030008000,0x8ccccccc0000cc5500007f1500c000cc00f000ff0c0400000f050c0c23333333233333334000440050005500,0xffffffff73333333ffff0000ffff80c0ff05ff00ff05ff00f0f0fffff0f0f3f3ccccccccdcccccccafffaaffafffaaff⟩,
    ⟨0x44080040008000,0x8ccccccc0000cc5500007f1500c000cc00c000ff0c0400000c040c0c33333333333333334000440040005500,0xffffffff73333333ffff0000ffff80c0ff05ff00ff05ff00f0f0fffff0f0f3f3ccccccccccccccccafffaaffafffaaff⟩ ]

condensed_return_refutation covered 0x38c452918 0x88012008 records
  (include_str "../../../research/six-species-classification/condensed-returns/38c452918-88012008/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/38c452918-88012008/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/38c452918-88012008/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row38C452918N88012008
