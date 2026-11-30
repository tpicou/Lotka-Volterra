import Maths.SixSpeciesClassification.BulkDistinctLowGeSplitCoefficientBase

namespace Maths.SixSpeciesClassification.BulkDistinct.LowGeSharedSigns

open Maths.SixSpeciesClassification.BulkDistinct.LowGeSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem sign_c78_0 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c78_0 f l x s v := by
  have hid : c78_0 f l x s v=((f*((l*((1+s)*(1+x)))+(s*x)))+((l*((x*((s*(1+v))+1))+((1+v)*(1+s))))+(s*x))) := by
    dsimp only [b11, b12, b14, b15, b16, b2, b22, b23, b3, b30, b31, b4, b7, b8, b9, c10_0, c13_0, c20_0, c21_0, c24_0, c25_0, c28_0, c29_0, c32_0, c77_0, c78_0]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.BulkDistinct.LowGeSharedSigns
