import Maths.SixSpeciesClassification.B01PhiChart2Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart2

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem coeff_26 (f x s r m : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hr:0<r) (hm:0<m) : 0<c85_26 f x s r m := by
  have hid : c85_26 f x s r m=((1+r)*((1+r)*((1+r)*((1+s)*((1+s)*((1+x)*(f*((f*(x*((x*((1+m)*((r*(1+m))+m)))+((r*(1+m))+m))))+((1+x)*((x*((1+m)*((r*(1+m))+m)))+((r*((1+m)*(1+m)))+(m*((m*1)+2))))))))))))) := by
    dsimp only [b12, b13, b14, b15, b16, b2, b3, b46, b47, b48, b49, b5, b7, b73, b74, b8, b9, c10_1, c1_0, c21_0, c22_0, c23_2, c24_2, c27_2, c30_0, c31_0, c32_0, c33_2, c34_2, c35_2, c37_3, c38_1, c39_2, c40_2, c41_2, c4_0, c50_2, c51_3, c59_1, c60_1, c61_1, c63_2, c64_2, c65_8, c66_2, c67_2, c68_17, c69_0, c6_0, c71_1, c72_26, c77_0, c78_3, c79_3, c80_3, c81_3, c82_3, c83_20, c84_20, c85_26]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart2
