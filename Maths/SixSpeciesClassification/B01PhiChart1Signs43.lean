import Maths.SixSpeciesClassification.B01PhiChart1Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart1

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem coeff_43 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c95_43 f l x s v := by
  have hid : c95_43 f l x s v=((1+s)*((1+x)*((1+x)*((1+f)*((1+f)*(f^2*((f*((f*(1+l))+((l*((l*v)+((1+v)*2)))+2)))+((l*((l*((1+v)*v))+((v*2)+1)))+1)))))))) := by
    dsimp only [b11, b12, b13, b14, b15, b2, b3, b4, b6, b7, b9, c0_0, c16_0, c17_1, c18_1, c19_1, c22_1, c24_0, c25_0, c26_2, c27_2, c30_2, c39_3, c40_5, c42_1, c43_1, c44_1, c5_0, c72_1, c73_1, c74_1, c75_0, c76_2, c77_2, c78_15, c79_1, c80_1, c81_1, c82_29, c8_0, c95_43]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart1
