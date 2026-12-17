import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row5CBC28404NA028000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x100c000020800000,0xff7fffff0000ffcc0000ffcc00b000ff00ff00ff0b0805000a08000030033333003333334544000055440000,0xffffffff00800000ffff0000ffff0000ff0cff00ff00ff00f4f7f0fff5f7ffffccccccccffccccccbabbaaffaabbffff⟩,
    ⟨0x1040000020800000,0xff7fffff0000ffcc0000ffcc00b000ff00ff00ff0b0d05050a08000030103333003333334544000055440000,0xffffffff00800000ffff0000ffff0000ff40ff00ff00ff00f0f0f0f0f0f0f0f0ccccccccffccccccbabaaafaaabbffff⟩,
    ⟨0x40500020800000,0xff7fffff0000cfcc0000ffcc00b000ff00ff00ff0b0d05050a08000030103333003333334544000055440000,0xffffffff00800000ffff1010ffff0033ff40ff00ff00ff00f0f0f0f0f0f0f0f0ccccccccffccccccaabafafaaabbffff⟩,
    ⟨0xc500020800000,0xff7fffff0000cfcc0000ffcc00b300ff00ff00ff0b0805000a08000033133333003333334544000055440000,0xffffffff00800000ffff1013ffff0033ff0cff00ff00ff00f4f7f0fff5f7ffffccccccccffccccccaabbfaffaabbffff⟩ ]

condensed_return_refutation covered 0x5cbc28404 0xa028000 records
  (include_str "../../../research/six-species-classification/condensed-returns/5cbc28404-a028000/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/5cbc28404-a028000/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/5cbc28404-a028000/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row5CBC28404NA028000
