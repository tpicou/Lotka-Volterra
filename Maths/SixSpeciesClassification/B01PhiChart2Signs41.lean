import Maths.SixSpeciesClassification.B01PhiChart2Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart2

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem coeff_41 (f x s r m : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hr:0<r) (hm:0<m) : 0<c85_41 f x s r m := by
  have hid : c85_41 f x s r m=((1+r)*((1+r)*((1+s)*((1+x)*((f*((f*((x*((x*(2*((r*((1+m)*((m*2)+3)))+(m*((m*2)+3)))))+((r*((1+m)*((m*4)+9)))+(m*((m*4)+9)))))+((r*((1+m)*((m*1)+3)))+(m*((m*1)+3)))))+((x*((x*(2*((r*((1+m)*((m*2)+5)))+(m*(2*((m*1)+2))))))+((r*((m*((m*6)+24))+19))+(m*(3*((m*2)+5))))))+((r*((m*((m*2)+9))+8))+(m*(2*((m*1)+3)))))))+((1+x)*((x*(2*((r*((1+m)*2))+m)))+((r*((m*4)+5))+(m*2))))))))) := by
    dsimp only [b11, b12, b13, b14, b15, b16, b2, b3, b5, b57, b58, b7, b70, b73, b74, b8, b9, c0_0, c10_0, c17_1, c19_1, c20_2, c21_0, c22_0, c23_2, c23_3, c24_2, c24_3, c27_2, c27_3, c28_0, c29_2, c30_0, c31_0, c32_0, c33_2, c33_3, c34_2, c34_3, c35_2, c35_3, c36_1, c37_3, c37_4, c37_5, c38_0, c39_0, c39_1, c40_0, c40_1, c41_0, c41_1, c4_0, c52_0, c53_0, c53_1, c54_0, c54_1, c55_0, c56_0, c56_1, c59_0, c60_0, c61_0, c62_0, c63_0, c63_1, c64_2, c64_3, c65_14, c65_15, c66_0, c66_1, c67_0, c67_1, c68_27, c68_28, c69_0, c6_0, c71_0, c71_1, c72_41, c75_0, c75_1, c76_28, c83_31, c84_31, c85_41]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart2
