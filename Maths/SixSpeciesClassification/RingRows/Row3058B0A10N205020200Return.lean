import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.RingRows.Row3058B0A10N205020200

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x102200000800c000,0xbf233f030000ba2a0000aaaa00f000f000ff00ff0f030f0305050f0f30003000330033004555555555555555,0xffffffff4050c0f0ffff4555ffff5555ff03ff03ff00ff00f0f0f0f0fafaf0f0cfffcfffccffccffbaaaaaaaaaaaaaaa⟩,
    ⟨0x1022000048000000,0xbf230f030000ba2a0000fafa00f000f000ff00ff0f030f0305050f0f30003000330033004555555555555555,0xffffffff4050c0f0ffff0000ffff0000ff03ff03ff00ff00f0f0f0f0fafaf0f0cfffcfffccffccffbaaaaaaaaaaaaaaa⟩,
    ⟨0x120000000800c000,0xbf003f000000ba0a0000aaaa00ff00ff00ff00ff0f000f0005050f0f30003000330033004555555555555555,0xffffffff4050c0f0ffff4555ffff5555ff00ff00ff00ff00f0f0f0f0fafaf0f0cfffcfffccffccffbaaaaaaaaaaaaaaa⟩,
    ⟨0x1200000048000000,0xbf000f000000ba0a0000fafa00ff00ff00ff00ff0f000f0005050f0f30003000330033004555555555555555,0xffffffff4050c0f0ffff0000ffff0000ff00ff00ff00ff00f0f0f0f0fafaf0f0cfffcfffccffccffbaaaaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x3058b0a10 0x205020200 records
  (include_str "../../../research/six-species-classification/ring-rows/3058b0a10-205020200/cover.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/3058b0a10-205020200/cover.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/3058b0a10-205020200/cover.rules")

end Maths.SixSpeciesClassification.RingRows.Row3058B0A10N205020200
