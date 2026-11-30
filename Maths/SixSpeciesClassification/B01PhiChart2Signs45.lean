import Maths.SixSpeciesClassification.B01PhiChart2Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart2

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem coeff_45 (f x s r m : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hr:0<r) (hm:0<m) : 0<c85_45 f x s r m := by
  have hid : c85_45 f x s r m=((1+r)*((1+r)*((1+s)*((1+x)*((f*((f*((x*((x*(2*((r*((1+m)*((m*3)+4)))+(m*((m*3)+4)))))+((r*((1+m)*((m*6)+11)))+(m*((m*6)+11)))))+((r*((1+m)*((m*1)+4)))+(m*((m*1)+4)))))+((x*((x*(2*((r*((1+m)*(3*((m*1)+2))))+(m*((m*3)+5)))))+((r*((1+m)*((m*10)+21)))+(m*((m*10)+19)))))+((r*((m*((m*4)+12))+9))+(m*(4*((m*1)+2)))))))+((1+x)*((1+x)*(2*((r*((1+m)*2))+m))))))))) := by
    dsimp only [b11, b12, b13, b14, b15, b16, b2, b3, b46, b47, b48, b49, b5, b57, b58, b7, b70, b73, b74, b8, b9, c0_0, c10_0, c10_1, c17_1, c19_1, c1_0, c20_2, c20_3, c21_0, c22_0, c23_2, c23_3, c23_4, c24_2, c24_3, c24_4, c27_2, c27_3, c27_4, c28_0, c28_1, c29_2, c29_3, c30_0, c31_0, c32_0, c33_2, c33_3, c33_4, c34_2, c34_3, c34_4, c35_2, c35_3, c35_4, c36_1, c37_3, c37_4, c37_5, c37_6, c38_0, c38_1, c39_0, c39_1, c39_2, c40_0, c40_1, c40_2, c41_0, c41_1, c41_2, c43_1, c44_3, c45_3, c4_0, c50_3, c51_4, c52_0, c53_1, c54_1, c55_1, c56_1, c56_2, c59_0, c59_1, c60_0, c60_1, c61_0, c61_1, c62_0, c63_0, c63_1, c63_2, c64_2, c64_3, c64_4, c65_14, c65_15, c65_16, c66_0, c66_1, c66_2, c67_0, c67_1, c67_2, c68_30, c68_31, c69_0, c6_0, c71_0, c71_1, c72_45, c75_1, c75_2, c76_31, c77_0, c78_4, c79_4, c80_4, c81_4, c82_4, c83_34, c84_34, c85_45]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart2
