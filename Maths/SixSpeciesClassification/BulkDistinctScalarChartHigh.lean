import Maths.SixSpeciesClassification.BulkDistinctScalarChartHighParameters
import Maths.SixSpeciesClassification.BulkDistinctHighSplitCoefficient

namespace Maths.SixSpeciesClassification.BulkDistinct
open Parameters

theorem hR_high (z : Parameters) (hz : Positives z) (he : 1<z.e)
    (hC2 : 0<z.C2n) (hw : 0≤z.omega) : 0<z.HR := by
  exact hR_high_of_coefficients HighSplitCoefficient.high_positive z hz he hC2 hw

end Maths.SixSpeciesClassification.BulkDistinct
