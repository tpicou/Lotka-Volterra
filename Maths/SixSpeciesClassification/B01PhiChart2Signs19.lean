import Maths.SixSpeciesClassification.B01PhiChart2Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart2

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem coeff_19 (f x s r m : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hr:0<r) (hm:0<m) : 0<c85_19 f x s r m := by
  have hid : c85_19 f x s r m=((1+r)*((1+r)*((1+s)*((1+x)*((f*((x*((x*((1+m)*(2*((s*((1+m)*((1+r)*((r*(1+m))+m))))+((r*((r*((1+m)*(1+m)))+((1+m)*(m*2))))+m^2)))))+((1+m)*((s*((1+m)*((1+r)*(4*((r*(1+m))+m)))))+((r*((r*((1+m)*((1+m)*4)))+((1+m)*((m*8)+1))))+(m*((m*4)+1)))))))+((s*((1+m)*((1+m)*((1+r)*(2*((r*(1+m))+m))))))+((r*((r*((1+m)*((1+m)*((1+m)*2))))+((1+m)*(m*((m*4)+5)))))+(m^2*((m*2)+3))))))+((1+m)*((1+x)*((x*(2*((s*((1+m)*((1+r)*((r*(1+m))+m))))+((r*((r*((1+m)*(1+m)))+((1+m)*(m*2))))+m^2))))+((s*((1+m)*((1+r)*(2*((r*(1+m))+m)))))+((r*((r*((1+m)*((1+m)*2)))+((1+m)*((m*4)+1))))+(m*((m*2)+1)))))))))))) := by
    dsimp only [b12, b13, b14, b15, b16, b18, b2, b3, b42, b5, b7, b73, b74, b8, b9, c10_1, c17_0, c19_0, c1_0, c20_1, c21_0, c22_0, c23_1, c23_2, c24_1, c24_2, c27_1, c27_2, c28_1, c29_1, c30_0, c31_0, c32_0, c33_1, c33_2, c34_1, c34_2, c35_1, c35_2, c36_0, c37_1, c37_2, c37_3, c38_1, c39_1, c39_2, c40_1, c40_2, c41_1, c41_2, c43_0, c44_1, c45_1, c4_0, c51_1, c59_1, c60_1, c61_1, c62_0, c63_1, c63_2, c64_1, c64_2, c65_6, c65_7, c66_1, c66_2, c67_1, c67_2, c68_13, c69_0, c6_0, c71_1, c72_19, c77_0, c78_1, c79_1, c80_1, c81_1, c82_1, c83_14, c84_14, c85_19]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart2
