import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row7238A1208N321000200

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x100023000004400,0xf3f0f3f00000f3f00000000000af00af00ff00ff0f0f050f0f0f0f0f23000300000033004455555555555555,0xffffffff0000040fffff040fffffffffff00ff10ff00ff00f0f0f2f0f0f0f0f0cccfdcffccffccffabaaaaaaaaaaaaaa⟩,
    ⟨0x100063000000000,0xfff0fff00000f3f00000000000af00af00ff00ff0f0f050f0f0f0f0f23000300000033004455555555555555,0xffffffff00000000ffff040fffffffffff00ff10ff00ff00f0f0f2f0f0f0f0f0cccfdcffccffccffabaaaaaaaaaaaaaa⟩,
    ⟨0x100120000004400,0xf300f3000000f3000000000000bf00ff00ff00ff0f0f050f0f0f0f0f23000300000033004455555555555555,0xffffffff0000040fffff040fffffffffff00ff00ff00ff00f0f0f2f0f0f0f0f0cccfdcffccffccffabaaaaaaaaaaaaaa⟩,
    ⟨0x100160000000000,0xff00ff000000f3000000000000bf00ff00ff00ff0f0f050f0f0f0f0f23000300000033004455555555555555,0xffffffff00000000ffff040fffffffffff00ff00ff00ff00f0f0f2f0f0f0f0f0cccfdcffccffccffabaaaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x7238a1208 0x321000200 records
  (include_str "../../../research/six-species-classification/four-gain/7238a1208-321000200/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/7238a1208-321000200/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/7238a1208-321000200/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row7238A1208N321000200
