import Maths.SixSpeciesClassification.BulkDistinctLowLtSplitCoefficientBase

namespace Maths.SixSpeciesClassification.BulkDistinct.LowLtSharedSigns

open Maths.SixSpeciesClassification.BulkDistinct.LowLtSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem sign_c83_1 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c83_1 f x s v w := by
  have hid : c83_1 f x s v w=((f*((x*((s*((v*((w*2)+1))+(w*2)))+((1+v)*(w*2))))+((1+s)*(w*((v*1)+2)))))+((1+v)*((1+s)*((1+x)*(w*2))))) := by
    dsimp only [b11, b12, b14, b15, b16, b2, b21, b22, b3, b6, b7, b8, b9, c10_0, c13_0, c13_1, c17_0, c18_0, c19_0, c20_0, c23_0, c23_1, c24_0, c24_1, c25_0, c25_1, c26_0, c26_1, c30_0, c30_1, c31_1, c32_0, c33_0, c34_0, c35_1, c4_0, c82_0, c83_1]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.BulkDistinct.LowLtSharedSigns
