import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row36ACA1404N20A021000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x100c000020800000,0xff4c00000000dccc0000ffcc00b300ff00ff00ff0b0800000a0a0a0a30333333003333334544000055555555,0xffffffff00a000a0ffff0000ffff0000ff4cff00ff00ff00f4f5f0f5f5f5f5f5ccccccccffccccccbaaaaaaaaaaaaaaa⟩,
    ⟨0x1040000020800000,0xff4c00000000d0cc0000ffcc00b000f000ff00ff0b0c00000a0a0a0a30333033003333334544000055555555,0xffffffff00a000a0ffff0000ffff0000ff4cff00ff00ff00f0f0f0f0f0f0f0f0ccccccccffccccccbaaaaaaaaaaaaaaa⟩,
    ⟨0x40500020800000,0xff4cff000000c0cc0000ffcc00b000f000ff00ff0a0c0f000a0a0a0a30333033003333334544050055555555,0xffffffff00a000a0ffff3333ffff0033ff4cff00ff00ff00f0f0f0f0f0f0f0f0ccccccccffccccccaaaafaaaaaaaaaaa⟩,
    ⟨0xc500020800000,0xff4cff000000cccc0000ffcc00b300ff00ff00ff0a080f000a0a0a0a33333333003333334544050055555555,0xffffffff00a000a0ffff3333ffff0033ff4cff00ff00ff00f4f5f0f5f5f5f5f5ccccccccffccccccaaaafaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x36aca1404 0x20a021000 records
  (include_str "../../../research/six-species-classification/condensed-returns/36aca1404-20a021000/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/36aca1404-20a021000/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/36aca1404-20a021000/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row36ACA1404N20A021000
