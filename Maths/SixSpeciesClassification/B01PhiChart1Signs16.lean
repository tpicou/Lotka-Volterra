import Maths.SixSpeciesClassification.B01PhiChart1Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart1

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem coeff_16 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c95_16 f l x s v := by
  have hid : c95_16 f l x s v=((1+s)*((1+x)*((1+x)*((1+f)*((1+f)*(f^2*((f*((f*((1+l)*((l*(1+s))+s)))+((l*((l*((s*((1+v)*2))+((v*1)+2)))+(2*((s*((v*1)+2))+1))))+(s*2))))+((l*((l*((1+v)*((s*(1+v))+1)))+((s*((1+v)*2))+1)))+s)))))))) := by
    dsimp only [b11, b12, b13, b14, b15, b2, b20, b21, b3, b4, b6, b7, b9, c16_0, c17_1, c18_0, c19_0, c22_0, c24_0, c25_0, c26_2, c27_2, c30_2, c39_1, c40_1, c42_1, c43_1, c44_1, c5_0, c72_1, c73_1, c74_1, c75_0, c76_2, c77_2, c78_6, c79_1, c80_1, c81_1, c82_11, c8_0, c95_16]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart1
