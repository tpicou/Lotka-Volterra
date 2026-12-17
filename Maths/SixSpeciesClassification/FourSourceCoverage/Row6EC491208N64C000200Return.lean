import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row6EC491208N64C000200

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x100000002304400,0xf3f000000000f3f00000f3f000af00ff00af00ff0f0f0f0f050f0f0f23000000030033004455555555555555,0xffffffff040fffffffff0000ffff040fff00ff00ff10ff00f0f0f0f0f2f0f0f0cccfccffdcffccffabaaaaaaaaaaaaaa⟩,
    ⟨0x100000006300000,0xf3f000000000fff00000fff000af00ff00af00ff0f0f0f0f050f0f0f23000000030033004455555555555555,0xffffffff040fffffffff0000ffff0000ff00ff00ff10ff00f0f0f0f0f2f0f0f0cccfccffdcffccffabaaaaaaaaaaaaaa⟩,
    ⟨0x100000012004400,0xf30000000000f3000000f30000af00ff00ff00ff0f0f0f0f050f0f0f23000000030033004455555555555555,0xffffffff040fffffffff0000ffff040fff00ff00ff00ff00f0f0f0f0f2f0f0f0cccfccffdcffccffabaaaaaaaaaaaaaa⟩,
    ⟨0x100000016000000,0xf30000000000ff000000ff0000af00ff00ff00ff0f0f0f0f050f0f0f23000000030033004455555555555555,0xffffffff040fffffffff0000ffff0000ff00ff00ff00ff00f0f0f0f0f2f0f0f0cccfccffdcffccffabaaaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x6ec491208 0x64c000200 records
  (include_str "../../../research/six-species-classification/four-gain/6ec491208-64c000200/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/6ec491208-64c000200/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/6ec491208-64c000200/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row6EC491208N64C000200
