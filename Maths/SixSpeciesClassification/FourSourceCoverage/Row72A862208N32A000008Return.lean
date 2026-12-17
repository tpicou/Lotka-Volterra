import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row72A862208N32A000008

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x100045000002200,0xf5f0f5f00000f5f00000000000cf00cf00ff00ff0f0f030f0f0f0f0f22333333333333334500050055005500,0xffffffff0000020fffff020fffffffffff00ff10ff00ff00f0f0f4f0f0f0f0f0cdccccccccccccccaaffbaffaaffaaff⟩,
    ⟨0x100065000000000,0xfff0fff00000f5f00000000000cf00cf00ff00ff0f0f030f0f0f0f0f22333333333333334500050055005500,0xffffffff00000000ffff020fffffffffff00ff10ff00ff00f0f0f4f0f0f0f0f0cdccccccccccccccaaffbaffaaffaaff⟩,
    ⟨0x100140000002200,0xf500f5000000f5000000000000cf00ff00ff00ff0f0f030f0f0f0f0f22333333333333334500050055005500,0xffffffff0000020fffff020fffffffffff00ff00ff00ff00f0f0f4f0f0f0f0f0cdccccccccccccccaaffbaffaaffaaff⟩,
    ⟨0x100160000000000,0xff00ff000000f5000000000000cf00ff00ff00ff0f0f030f0f0f0f0f22333333333333334500050055005500,0xffffffff00000000ffff020fffffffffff00ff00ff00ff00f0f0f4f0f0f0f0f0cdccccccccccccccaaffbaffaaffaaff⟩ ]

condensed_return_refutation covered 0x72a862208 0x32a000008 records
  (include_str "../../../research/six-species-classification/four-gain/72a862208-32a000008/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/72a862208-32a000008/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/72a862208-32a000008/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row72A862208N32A000008
