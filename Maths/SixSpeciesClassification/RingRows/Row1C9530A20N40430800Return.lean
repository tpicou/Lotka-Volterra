import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.RingRows.Row1C9530A20N40430800

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x1028440000000000,0xffff55550000f3ff0000ffff00df0044003300000f0204000000000023331111000000005054000055550000,0xffffffff00000000ffff0400ffff0000ff20ff33ff00fffff0fcf0fcf0ffffffdcccccccffffffffaeaabfffaaaaaaaa⟩,
    ⟨0x1428000000000000,0xffff55550000ffff0000ffff00df0000003300000f0200000000000023331111000000005054000055550000,0xffffffff00000000ffff0000ffff0000ff20ff33ff00fffff0fcf0fcf0ffffffdcccccccffffffffaeaabfffaaaaaaaa⟩,
    ⟨0x28440030000000,0xafff55550000f3ff0000ffff00df0044003300000f0204000300000023331111000000005054000055550000,0xffffffff10000000ffff0400ffff0000ff20ff33ff00fffff0fcf0fcf0ffffffdcccccccffffffffaeaabfffaaaaaaaa⟩,
    ⟨0x428000030000000,0xafff55550000ffff0000ffff00df0000003300000f0200000300000023331111000000005054000055550000,0xffffffff10000000ffff0000ffff0000ff20ff33ff00fffff0fcf0fcf0ffffffdcccccccffffffffaeaabfffaaaaaaaa⟩ ]

condensed_return_refutation covered 0x1c9530a20 0x40430800 records
  (include_str "../../../research/six-species-classification/ring-rows/1c9530a20-40430800/cover.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/1c9530a20-40430800/cover.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/1c9530a20-40430800/cover.rules")

end Maths.SixSpeciesClassification.RingRows.Row1C9530A20N40430800
