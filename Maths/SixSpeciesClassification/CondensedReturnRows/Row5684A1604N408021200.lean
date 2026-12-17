import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row5684A1604N408021200

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x10000c0020008000,0xff005f5f0000b3000000ff0000ff00ff00ff00ff0b000a0a0a0a0a0a33003300000033004500555555555555,0xffffffff0000a0a0ffff4c5fffff0000ff00ff00ff00ff00f4f5f5f5f5f5f5f5ccffccffffffccffbaaaaaaaaaaaaaaa⟩,
    ⟨0x1000400020008000,0xff005f5f0000b0000000ff0000ff00ff00ff00ff0b000f0f0a0a0a0a33003300000033004500555555555555,0xffffffff0000a0a0ffff4c5fffff0000ff00ff00ff00ff00f0f0f0f0f0f0f0f0ccffccffffffccffbaaaaaaaaaaaaaaa⟩,
    ⟨0x10200c0000208000,0xff335f5f0000b3200000ff3300ff00ff000000ff0b020a0a0a0a0a0a33003300000033004511555555555555,0xffffffff0000a0a0ffff4c5fffff0000ff00ff00ff33ff00f4f5f5f5f5f5f5f5ccffccffffffccffbaaaaaaaaaaaaaaa⟩,
    ⟨0x1020400000208000,0xff335f5f0000b0200000ff3300ff00ff000000ff0b020f0f0a0a0a0a33003300000033004511555555555555,0xffffffff0000a0a0ffff4c5fffff0000ff00ff00ff33ff00f0f0f0f0f0f0f0f0ccffccffffffccffbaaaaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x5684a1604 0x408021200 records
  (include_str "../../../research/six-species-classification/condensed-returns/5684a1604-408021200/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/5684a1604-408021200/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/5684a1604-408021200/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row5684A1604N408021200
