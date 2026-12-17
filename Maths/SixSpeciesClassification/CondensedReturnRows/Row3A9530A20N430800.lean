import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row3A9530A20N430800

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1028440000000000,0xffff55550000f0ff0000ffff00df0044000000000f0204000000000023331111000000005055000055550000,0xffffffff00000000ffff0400ffff0000ff20ff30ff00fffff0fcf0fcf0ffffffdcccccccffffffffaeaaffffaaaaffff⟩,
    ⟨0x1428000000000000,0xffff00000000fcff0000ffff00df0000000000000f0200000000000023330000000000005055000055550000,0xffffffff00000000ffff0000ffff0000ff20ff30ff00fffff0fcf0fcf0ffffffdcccccccffffffffaeaaffffaaaaffff⟩,
    ⟨0x28440030000000,0xafff55550000f0ff0000ffff00cf0044003300000f0204000300000023331111000000005055000055550000,0xffffffff10000000ffff0400ffff0000ff20ff30ff00fffff0fcf0fcf0ffffffdcccccccffffffffaeaaffffaaaaffff⟩,
    ⟨0x428000030000000,0xafff00000000fcff0000ffff00cf0000003300000f0200000300000023330000000000005055000055550000,0xffffffff10000000ffff0000ffff0000ff20ff30ff00fffff0fcf0fcf0ffffffdcccccccffffffffaeaaffffaaaaffff⟩ ]

condensed_return_refutation covered 0x3a9530a20 0x430800 records
  (include_str "../../../research/six-species-classification/condensed-returns/3a9530a20-430800/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/3a9530a20-430800/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/3a9530a20-430800/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row3A9530A20N430800
