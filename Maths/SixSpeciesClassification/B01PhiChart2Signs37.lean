import Maths.SixSpeciesClassification.B01PhiChart2Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart2

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem coeff_37 (f x s r m : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hr:0<r) (hm:0<m) : 0<c85_37 f x s r m := by
  have hid : c85_37 f x s r m=((1+m)*((1+r)*((1+x)*((f*((x*((x*(2*((s*((1+m)*((1+r)*((r*(1+m))+m))))+((r*((r*((1+m)*(1+m)))+((1+m)*(m*2))))+m^2))))+((s*((1+m)*((1+r)*(6*((r*(1+m))+m)))))+((r*((r*((1+m)*((1+m)*6)))+((1+m)*((m*12)+1))))+(m*((m*6)+1))))))+(2*((s*((1+m)*((1+r)*(2*((r*(1+m))+m)))))+((r*((r*((1+m)*((1+m)*2)))+((1+m)*((m*4)+1))))+(m*((m*2)+1)))))))+((1+x)*((x*(2*((s*((1+m)*((1+r)*((r*(1+m))+m))))+((r*((r*((1+m)*(1+m)))+((1+m)*(m*2))))+m^2))))+((s*((1+m)*((1+r)*(2*((r*(1+m))+m)))))+((r*((r*((1+m)*((1+m)*2)))+((1+m)*((m*4)+1))))+(m*((m*2)+1)))))))))) := by
    dsimp only [b12, b13, b14, b15, b16, b18, b2, b3, b5, b7, b8, b9, c0_0, c10_1, c17_0, c17_1, c19_0, c19_1, c1_0, c20_1, c20_3, c23_1, c23_4, c24_1, c24_4, c27_1, c27_4, c28_1, c29_1, c29_3, c33_1, c33_4, c34_1, c34_4, c35_1, c35_4, c36_0, c36_1, c37_1, c37_2, c37_5, c37_6, c38_1, c39_1, c39_2, c40_1, c40_2, c41_1, c41_2, c59_1, c60_1, c61_1, c62_0, c63_1, c63_2, c64_1, c64_4, c65_12, c65_13, c66_1, c66_2, c67_1, c67_2, c68_25, c69_0, c6_0, c71_1, c72_37, c85_37]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart2
