import Maths.SixSpeciesClassification.BulkDistinctHighSplitCoefficientBase

namespace Maths.SixSpeciesClassification.BulkDistinct.HighSharedSigns

open Maths.SixSpeciesClassification.BulkDistinct.HighSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem sign_c81_27 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_27 f g l u s := by
  have hid : c81_27 f g l u s=((1+s)*((1+s)*((1+u)*((1+f)*((1+f)*((f*((f*((f*(1+u))+((g*l)+((1+u)*((u*1)+3)))))+((g*((l*((u*((u*1)+2))+2))+((1+u)*u)))+((1+u)*((u*2)+3)))))+((1+u)*((g*((g*(u*l))+((l*(1+u))+u)))+(1+u))))))))) := by
    dsimp only [b11, b12, b13, b14, b15, b2, b3, b4, b5, b7, b9, c10_1, c17_0, c1_0, c24_0, c25_0, c26_4, c27_4, c31_4, c34_4, c35_4, c36_4, c39_4, c40_1, c41_1, c51_4, c52_4, c53_4, c54_4, c55_6, c56_6, c57_6, c58_6, c61_2, c62_2, c63_2, c65_2, c66_2, c67_2, c6_0, c70_4, c71_13, c72_2, c73_27, c74_0, c75_0, c76_6, c77_6, c78_6, c79_6, c80_6, c81_27]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.BulkDistinct.HighSharedSigns
