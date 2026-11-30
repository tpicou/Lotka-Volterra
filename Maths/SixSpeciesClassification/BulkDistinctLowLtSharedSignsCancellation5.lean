import Maths.SixSpeciesClassification.BulkDistinctLowLtSplitCoefficientBase

namespace Maths.SixSpeciesClassification.BulkDistinct.LowLtSharedSigns

open Maths.SixSpeciesClassification.BulkDistinct.LowLtSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem sign_c96_21 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c96_21 f x s v w := by
  have hid : c96_21 f x s v w=((1+w)*((1+v)*((1+s)*(v^3*f^3)))) := by
    dsimp only [b14, b15, b16, b2, b6, b7, b8, b86, b9, c0_0, c10_1, c13_1, c17_0, c18_0, c19_1, c1_0, c20_1, c25_2, c26_5, c30_6, c31_11, c35_11, c4_0, c5_0, c65_11, c66_11, c67_11, c68_16, c87_0, c88_1, c89_1, c90_1, c91_1, c92_1, c93_1, c94_1, c95_21, c96_21]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.BulkDistinct.LowLtSharedSigns
