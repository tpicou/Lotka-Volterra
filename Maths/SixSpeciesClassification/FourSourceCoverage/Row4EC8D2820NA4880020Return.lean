import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row4EC8D2820NA4880020

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x104002200500000,0xcfcfffff0000f5f50000f0f000f5000000f000000f030f0f0f0f0f0f30330022333333334105005500000000,0xffffffff10100000ffff0002ffff0f0fff02ffffff0ffffff0f4f0f0f0f0f0f0cdccccccccccccccaabaaaaaafffffff⟩,
    ⟨0x106000000500000,0xcfcfffff0000ffff0000f0f000f5000000f000000f030f0f0f0f0f0f30330000333333334105005500000000,0xffffffff10100000ffff0000ffff0000ff02ffffff0ffffff0f4f0f0f0f0f0f0cdccccccccccccccaabaaaaaafffffff⟩,
    ⟨0x114002200000000,0xcfffffff0000f5f50000000000f50000000000000f030f0f0f0f0f0f20330022333333334105005500000000,0xffffffff00000000ffff0002ffff0f0fff02ffffff0ffffff0f4f0f0f0f0f0f0cdccccccccccccccaabaaaaaafffffff⟩,
    ⟨0x116000000000000,0xcfffffff0000ffff0000000000f50000000000000f030f0f0f0f0f0f20330000333333334105005500000000,0xffffffff00000000ffff0000ffff0000ff02ffffff0ffffff0f4f0f0f0f0f0f0cdccccccccccccccaabaaaaaafffffff⟩ ]

condensed_return_refutation covered 0x4ec8d2820 0xa4880020 records
  (include_str "../../../research/six-species-classification/four-gain/4ec8d2820-a4880020/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/4ec8d2820-a4880020/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/4ec8d2820-a4880020/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row4EC8D2820NA4880020
