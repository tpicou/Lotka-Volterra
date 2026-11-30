import Maths.SixSpeciesClassification.B01PhiChart2Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart2

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem coeff_48 (f x s r m : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hr:0<r) (hm:0<m) : 0<c85_48 f x s r m := by
  have hid : c85_48 f x s r m=((1+r)*((1+r)*((1+s)*((1+x)*((1+x)*(f*((f*((x*((1+m)*(2*((r*(1+m))+m))))+((r*(1+m))+m)))+((x*((1+m)*(2*((r*(1+m))+m))))+((r*((1+m)*((1+m)*2)))+(m*((m*2)+3))))))))))) := by
    dsimp only [b12, b13, b14, b15, b16, b2, b3, b46, b47, b48, b49, b5, b7, b73, b74, b8, b9, c0_0, c10_1, c17_1, c19_1, c1_0, c20_3, c21_0, c22_0, c23_2, c23_4, c24_2, c24_4, c27_2, c27_4, c28_1, c29_3, c30_0, c31_0, c32_0, c33_2, c33_4, c34_2, c34_4, c35_2, c35_4, c37_3, c37_6, c38_1, c39_2, c40_2, c41_2, c43_1, c44_5, c45_5, c4_0, c50_4, c51_6, c59_1, c60_1, c61_1, c63_2, c64_2, c64_4, c65_16, c66_2, c67_2, c68_32, c69_0, c6_0, c71_1, c72_48, c77_0, c78_6, c79_6, c80_6, c81_6, c82_6, c83_37, c84_37, c85_48]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart2
