import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.Hybrid.Point887Rows
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def records : List CondensedReturns.Record :=
  [ ⟨0x10442014000000,0xef33ee220000f3ff0000ffff00ff005f00ff00ff0f030e020300000033001300330033005000515555555555,0xffffffff10001155ffff0400ffff0000ff00ff20ff00ff00f0f0f0f5fcfffcffccffecffccffccffaabaaaaaaaaaaaaa⟩,
    ⟨0x10442018000000,0xef33ee220000f3ff0000ffff00ff005f00ff00ff0f030e020300000033001300330033005000515555555555,0xffffffff10001155ffff0400ffff0000ff00ff20ff00ff00f0f0f0f5fcfffcffccffecffccffccffaabaaeaaaaaaaaaa⟩,
    ⟨0x1044201c000000,0xef33ee220000f3ff0000ffff00ff005f00ff00ff0f030e020300000033001300330033005000515555555555,0xffffffff10001155ffff0400ffff0000ff00ff20ff00ff00f0f0f0f5fcfffcffccffecffccffccffaabaaeaaaaaaaaaa⟩,
    ⟨0x10442038000000,0xef33ee220000f3ff0000ffff00ff005f00ff00ff0f030e020300000033001300330033005000515555555555,0xffffffff10001155ffff0400ffff0000ff00ff20ff00ff00f0f0f0f5fcfffcffccffecffccffccffaabaaeaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x569198a20 0x440018200 records
  (include_str "../../../research/six-species-classification/joint30/569198a20-440018200/cover.cnf")
  (include_str "../../../research/six-species-classification/joint30/569198a20-440018200/cover.lrat")
  (include_str "../../../research/six-species-classification/joint30/569198a20-440018200/cover.rules")

end Maths.SixSpeciesClassification.Hybrid.Point887Rows
