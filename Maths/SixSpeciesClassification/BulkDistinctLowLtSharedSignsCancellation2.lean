import Maths.SixSpeciesClassification.BulkDistinctLowLtSplitCoefficientBase

namespace Maths.SixSpeciesClassification.BulkDistinct.LowLtSharedSigns

open Maths.SixSpeciesClassification.BulkDistinct.LowLtSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem sign_c96_9 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c96_9 f x s v w := by
  have hid : c96_9 f x s v w=((1+w)*((1+v)*((1+s)*(v^2*(f^2*((f*((s*((v*(1+w))+w))+((1+v)*w)))+((1+v)*((1+s)*w)))))))) := by
    dsimp only [b11, b14, b15, b16, b2, b21, b22, b6, b7, b8, b86, b9, c10_1, c13_1, c17_0, c18_0, c19_0, c1_0, c20_0, c23_1, c24_1, c25_1, c26_3, c30_3, c31_5, c35_5, c4_0, c5_0, c65_5, c66_5, c67_5, c68_7, c87_0, c88_1, c89_1, c90_1, c91_1, c92_1, c93_1, c94_1, c95_9, c96_9]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.BulkDistinct.LowLtSharedSigns
