import Maths.SixSpeciesClassification.B01PhiChart2Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart2

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem coeff_10 (f x s r m : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hr:0<r) (hm:0<m) : 0<c85_10 f x s r m := by
  have hid : c85_10 f x s r m=((1+m)*((1+r)*((1+x)*((f*((x*((x*((s*((s*((1+m)*((1+m)*((1+r)*((1+r)*((r*(1+m))+m))))))+((1+m)*((1+r)*(2*((r*((r*((1+m)*(1+m)))+((1+m)*(m*2))))+m^2))))))+((r*((r*((r*((1+m)*((1+m)*(1+m))))+((1+m)*((1+m)*(m*3)))))+((1+m)*(m^2*3))))+m^3)))+((s*((s*((1+m)*((1+m)*((1+r)*((1+r)*(3*((r*(1+m))+m)))))))+((1+m)*((1+r)*((r*((r*((1+m)*((1+m)*6)))+((1+m)*((m*12)+1))))+(m*((m*6)+1)))))))+((r*((r*((r*((1+m)*((1+m)*((1+m)*3))))+((1+m)*((1+m)*((m*9)+1)))))+((1+m)*(m*((m*9)+2)))))+(m^2*((m*3)+1))))))+((1+m)*((1+r)*((1+s)*(2*((s*((1+m)*((1+r)*((r*(1+m))+m))))+((r*((r*((1+m)*(1+m)))+((1+m)*(m*2))))+m^2))))))))+((1+x)*((x*((s*((s*((1+m)*((1+m)*((1+r)*((1+r)*((r*(1+m))+m))))))+((1+m)*((1+r)*(2*((r*((r*((1+m)*(1+m)))+((1+m)*(m*2))))+m^2))))))+((r*((r*((r*((1+m)*((1+m)*(1+m))))+((1+m)*((1+m)*(m*3)))))+((1+m)*(m^2*3))))+m^3)))+((1+m)*((1+r)*((1+s)*((s*((1+m)*((1+r)*((r*(1+m))+m))))+((r*((r*((1+m)*(1+m)))+((1+m)*(m*2))))+m^2))))))))))) := by
    dsimp only [b12, b13, b14, b15, b16, b18, b2, b3, b5, b7, b8, b9, c10_1, c17_0, c19_0, c1_0, c20_1, c23_1, c24_1, c27_1, c28_1, c29_1, c33_1, c34_1, c35_1, c36_0, c37_1, c37_2, c38_1, c39_1, c39_2, c40_1, c40_2, c41_1, c41_2, c59_1, c60_1, c61_1, c62_0, c63_1, c63_2, c64_1, c65_3, c65_4, c66_1, c66_2, c67_1, c67_2, c68_7, c69_0, c6_0, c71_1, c72_10, c85_10]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart2
