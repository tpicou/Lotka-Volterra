import Maths.SixSpeciesClassification.Hybrid.ADLaw

/-! At X the A and D populations vanish and F is resident. The B
population at X is at least its common value at U and V. E may be
absent. None of the three formal faces needs positive occupation. -/
namespace Maths.SixSpeciesClassification.Hybrid.AD.X
open Joint60Support.Species

set_option maxHeartbeats 4000000

theorem excludes (p : Parameters) (b₀ au cu eu cv dv ev bx cx ex fx : ℝ)
    (ua : p.r A - au - p.b * eu = 0)
    (uc : p.r C + p.e * b₀ - cu + p.f * eu = 0)
    (ue : p.r E + p.j * au + p.o * b₀ - eu = 0)
    (vc : p.r C + p.e * b₀ - cv + p.f * ev = 0)
    (vd : p.r D - p.h * cv - dv - p.i * ev = 0)
    (ve : p.r E + p.k * dv + p.o * b₀ - ev = 0)
    (xf : p.r F - p.l * bx - p.m * cx - fx = 0)
    (av : p.r A - p.b * ev ≤ 0)
    (dx : p.r D - p.h * cx - p.i * ex ≤ 0)
    (fu : p.r F - p.l * b₀ - p.m * cu ≤ 0)
    (ax : 0 < p.r A - p.b * ex)
    (bx0 : b₀ ≤ bx)
    (fx0 : 0 < fx)
    (Au : 0 < au) : False := by
  have xlo : cx < cu := by
    apply lt_of_mul_lt_mul_left _ p.hm.le
    linarith only [xf, fx0, fu, mul_le_mul_of_nonneg_left bx0 p.hl.le]
  have gap : eu < ev := by
    apply lt_of_mul_lt_mul_left _ p.hb.le
    linarith only [ua, av, Au]
  have ulo : cu < cv := by
    linarith only [uc, vc, mul_lt_mul_of_pos_left gap p.hf]
  have Elt : ex < ev := by
    apply lt_of_mul_lt_mul_left _ p.hb.le
    linarith only [av, ax]
  have Dv : 0 < dv := by
    apply lt_of_mul_lt_mul_left _ p.hk.le
    linarith only [ue, ve, gap, mul_pos p.hj Au]
  linarith only [dx, vd, Dv, mul_lt_mul_of_pos_left (xlo.trans ulo) p.hh,
    mul_lt_mul_of_pos_left Elt p.hi]

open Lean Elab Command in
run_cmd do
  for decl in #[``excludes] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.AD.X
