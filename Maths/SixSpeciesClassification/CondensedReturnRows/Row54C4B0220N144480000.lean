import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row54C4B0220N144480000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x100a480000000000,0xbaaafafa0000f2fa0000000000d800cc000000cc0d050f0f0f0f0f0f23333333033333335555050555555555,0xffffffff00000000ffff0c00ffff0c00ff23ff33ff03ff33f2faf0f0f0f0f0f0dcccccccccccccccaaaafafaaaaaaaaa⟩,
    ⟨0x1200480000000000,0xba0afafa0000f2fa0000000000da00cc000000cc0d000f0f0f000f0f23333333033333335555050555555555,0xffffffff00000000ffff0c00ffff0c00ff00ff00ff00ff00f2faf0f0f0f0f0f0dcccccccccccccccaaaafafaaaaaaaaa⟩,
    ⟨0x200480030000000,0xaa0afafa0000f2fa0000f0f000ca00cc00f000cc0d000f0f0f000f0f23333333033333335555050555555555,0xffffffff55550505ffff0c00ffff0c00ff00ff00ff00ff00f2faf0f0f0f0f0f0ccccccccfcccccccaaaafafaaaaaaaaa⟩,
    ⟨0xa480030000000,0xaaaafafa0000f2fa0000f0f000c800cc00f000cc0d050f0f0f0f0f0f23333333033333335555050555555555,0xffffffff55550505ffff0c00ffff0c00ff23ff33ff03ff33f2faf0f0f0f0f0f0ccccccccfcccccccaaaafafaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x54c4b0220 0x144480000 records
  (include_str "../../../research/six-species-classification/condensed-returns/54c4b0220-144480000/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/54c4b0220-144480000/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/54c4b0220-144480000/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row54C4B0220N144480000
