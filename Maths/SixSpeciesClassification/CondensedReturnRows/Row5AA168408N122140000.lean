import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row5AA168408N122140000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x10000a0048000000,0xf3f3ffff0000dcfc0000cccc00b800aa00c800aa0d0f000f0f0f0f0f23033333333333335555555505550555,0xffffffff0c0c0000ffff2303ffff3333ff00ff00ff00ff00f0f0faf0f0f0f0f0dcccccccccccccccaaaaaaaaeaaaaaaa⟩,
    ⟨0x1200000048000000,0xf3f3ffff0000dfff0000cccc00ba000000c800000d0f00000f0f0f0f23033333333333335555555505550555,0xffffffff0c0c0000ffff0000ffff0000ff00ff00ff00ff00f2f0f0f0f0f0f0f0dcccccccccccccccaaaaaaaaeaaaaaaa⟩,
    ⟨0x230000048000000,0xf3f3ffff0000dfff0000cccc00aa000000c800000d0f00000f0f0f0f23033333333333335555555505550555,0xffffffff0c0c0000ffff0000ffff0000ff55ff55ff05ff05f2f0f0f0f0f0f0f0ccfcccccccccccccaaaaaaaaeaaaaaaa⟩,
    ⟨0x300a0048000000,0xf3f3ffff0000dcfc0000cccc00a800aa00c800aa0d0f050f0f0f0f0f23033333333333335555555505550555,0xffffffff0c0c0000ffff2303ffff3333ff55ff55ff05ff05f0f0faf0f0f0f0f0ccfcccccccccccccaaaaaaaaeaaaaaaa⟩ ]

condensed_return_refutation covered 0x5aa168408 0x122140000 records
  (include_str "../../../research/six-species-classification/condensed-returns/5aa168408-122140000/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/5aa168408-122140000/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/5aa168408-122140000/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row5AA168408N122140000
