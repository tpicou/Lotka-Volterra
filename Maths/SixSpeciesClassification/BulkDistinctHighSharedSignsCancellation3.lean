import Maths.SixSpeciesClassification.BulkDistinctHighSplitCoefficientBase

namespace Maths.SixSpeciesClassification.BulkDistinct.HighSharedSigns

open Maths.SixSpeciesClassification.BulkDistinct.HighSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem sign_c80_7 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c80_7 f g l u s := by
  have hid : c80_7 f g l u s=((1+s)*((1+s)*((1+u)*((1+u)*((1+f)*((1+f)*((1+f)*(u*g)))))))) := by
    dsimp only [b11, b12, b13, b2, b3, b5, b7, b9, c16_0, c17_1, c1_0, c24_0, c25_0, c26_4, c27_4, c31_4, c55_7, c56_7, c57_7, c58_7, c6_0, c74_0, c75_0, c76_7, c77_7, c78_7, c79_7, c80_7, c8_0]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.BulkDistinct.HighSharedSigns
