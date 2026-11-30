import Maths.SixSpeciesClassification.B01PhiChart2Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart2

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem coeff_15 (f x s r m : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hr:0<r) (hm:0<m) : 0<c85_15 f x s r m := by
  have hid : c85_15 f x s r m=((1+r)*((1+r)*((1+s)*((1+x)*((f*((x*((x*((1+m)*(2*((s*((1+m)*((1+r)*((r*(1+m))+m))))+((r*((r*((1+m)*(1+m)))+((1+m)*(m*2))))+m^2)))))+((s*((1+m)*((1+m)*((1+r)*(5*((r*(1+m))+m))))))+((r*((r*((1+m)*((1+m)*((1+m)*5))))+((1+m)*(m*((m*10)+11)))))+(m^2*((m*5)+6))))))+((s*((1+m)*((1+r)*((r*((1+m)*((m*2)+3)))+(m*((m*2)+3))))))+((r*((r*((1+m)*((1+m)*((m*2)+3))))+((1+m)*(m*(2*((m*2)+3))))))+(m^2*((m*2)+3))))))+((1+x)*((x*((1+m)*(2*((s*((1+m)*((1+r)*((r*(1+m))+m))))+((r*((r*((1+m)*(1+m)))+((1+m)*(m*2))))+m^2)))))+((s*((1+m)*((1+m)*((1+r)*((r*((m*2)+3))+(m*2))))))+((r*((r*((1+m)*((1+m)*((m*2)+3))))+((1+m)*(m*(2*((m*2)+3))))))+(m^2*((m*2)+3))))))))))) := by
    dsimp only [b11, b12, b13, b14, b15, b16, b18, b2, b25, b26, b3, b5, b57, b58, b7, b70, b73, b74, b8, b9, c10_0, c17_0, c19_0, c20_0, c21_0, c22_0, c23_0, c23_2, c24_0, c24_2, c27_0, c27_2, c28_0, c29_0, c30_0, c31_0, c32_0, c33_0, c33_2, c34_0, c34_2, c35_0, c35_2, c36_0, c37_0, c37_1, c37_3, c38_0, c39_0, c39_1, c40_0, c40_1, c41_0, c41_1, c4_0, c52_0, c53_1, c54_1, c56_1, c59_0, c60_0, c61_0, c62_0, c63_0, c63_1, c64_0, c64_2, c65_5, c65_6, c66_0, c66_1, c67_0, c67_1, c68_10, c68_11, c69_0, c6_0, c71_0, c71_1, c72_15, c75_1, c76_11, c83_11, c84_11, c85_15]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart2
