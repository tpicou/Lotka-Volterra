import Maths.SixSpeciesClassification.B01PhiChart2Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart2

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem coeff_21 (f x s r m : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hr:0<r) (hm:0<m) : 0<c85_21 f x s r m := by
  have hid : c85_21 f x s r m=((1+r)*((1+r)*((1+s)*((1+x)*(f*((f*((x*((x*((1+m)*(2*((s*((1+m)*((1+r)*((r*(1+m))+m))))+((r*((r*((1+m)*(1+m)))+((1+m)*(m*2))))+m^2)))))+((s*((1+m)*((1+r)*((r*((1+m)*((m*2)+3)))+(m*((m*2)+3))))))+((r*((r*((1+m)*((1+m)*((m*2)+3))))+((1+m)*((m*((m*4)+7))+1))))+(m*((m*((m*2)+4))+1))))))+((s*((1+m)*((1+m)*((1+r)*((r*(1+m))+m)))))+((r*((r*((1+m)*((1+m)*(1+m))))+((1+m)*(m*((m*2)+3)))))+(m^2*((m*1)+2))))))+((1+x)*((x*((1+m)*(2*((s*((1+m)*((1+r)*((r*(1+m))+m))))+((r*((r*((1+m)*(1+m)))+((1+m)*(m*2))))+m^2)))))+((s*((1+m)*((1+r)*((r*((1+m)*((1+m)*2)))+(m*((m*2)+3))))))+((r*((r*((1+m)*((1+m)*((1+m)*2))))+((1+m)*((m*((m*4)+6))+1))))+(m*((m*((m*2)+4))+1)))))))))))) := by
    dsimp only [b12, b13, b14, b15, b16, b18, b2, b3, b42, b46, b47, b48, b49, b5, b7, b73, b74, b8, b9, c10_1, c17_0, c19_0, c1_0, c20_1, c21_0, c22_0, c23_1, c23_2, c24_1, c24_2, c27_1, c27_2, c28_1, c29_1, c30_0, c31_0, c32_0, c33_1, c33_2, c34_1, c34_2, c35_1, c35_2, c37_2, c37_3, c38_1, c39_2, c40_2, c41_2, c43_0, c44_2, c45_2, c4_0, c50_1, c51_2, c59_1, c60_1, c61_1, c63_2, c64_1, c64_2, c65_7, c66_2, c67_2, c68_14, c69_0, c6_0, c71_1, c72_21, c77_0, c78_2, c79_2, c80_2, c81_2, c82_2, c83_16, c84_16, c85_21]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart2
