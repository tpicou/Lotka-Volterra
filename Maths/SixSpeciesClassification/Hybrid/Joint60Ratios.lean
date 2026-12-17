import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

/-! A division-free obstruction for the common scalar rows of points 1781 and 869.
A letter followed by a support denotes a population. For example, CU is the
population of C at U. Rates use the prefix G. P is the conditional average
of the occupied members of the pair R, R'. The coefficient e may vanish.
Only the equations needed for the five mass comparisons occur below. -/
namespace Maths.SixSpeciesClassification.Hybrid.Joint60Ratios

set_option maxHeartbeats 4000000

private theorem cancel_gain {w v a x y p q : ℝ}
    (hw : 0 < w) (hv : 0 < v) (ha : 0 < a)
    (low : a * x < p) (high : -q < a * y) (mass : w * p ≤ v * (-q)) :
    w * x < v * y := by
  apply lt_of_mul_lt_mul_left _ ha.le
  linarith only [mul_lt_mul_of_pos_left low hw, mass, mul_lt_mul_of_pos_left high hv]

/-- No strictly positive masses U,V,W,L,P satisfy the five comparisons.
The comparisons themselves force strict signs at V and L whenever needed,
so no strictness assumption on a nonpositive growth entry is required. -/
theorem excludes
    {a b c e f g h i j k l m n : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hf : 0 < f) (hg : 0 ≤ g) (hh : 0 < h) (hi : 0 < i)
    (hj : 0 ≤ j) (hk : 0 < k) (hl : 0 ≤ l) (hm : 0 < m) (hn : 0 ≤ n)
    {rA rC rD rE rF : ℝ}
    {AU CU EU CV DV EV CL DL FL BW EW FW AP BP DP FP : ℝ}
    (hAU : 0 < AU) (hCU : 0 < CU) (hEU : 0 < EU) (hDV : 0 < DV)
    (hDL : 0 ≤ DL) (hFL : 0 < FL) (hBW : 0 ≤ BW) (hFW : 0 < FW)
    (hAP : 0 ≤ AP) (hBP : 0 ≤ BP) (hFP : 0 ≤ FP)
    (eqAU : rA - AU - b * EU = 0)
    (eqCU : rC - CU + f * EU = 0)
    (eqCV : rC - CV + f * EV = 0)
    (eqDV : rD - h * CV - DV - i * EV = 0)
    (eqEV : rE + k * DV - EV = 0)
    (eqDL : rD - h * CL - DL = 0)
    (eqFL : rF - m * CL + n * DL - FL = 0)
    (eqFW : rF - l * BW - FW = 0)
    (eqDP : rD - DP = 0)
    {GAL GAV GCW GCP GDU GDW GEP GEL GFV GFU : ℝ}
    (rateAL : GAL = rA + a * DL + c * FL)
    (rateAV : GAV = rA + a * DV - b * EV)
    (rateCW : GCW = rC + e * BW + f * EW + g * FW)
    (rateCP : GCP = rC + e * BP + g * FP)
    (rateDU : GDU = rD - h * CU - i * EU)
    (rateDW : GDW = rD - i * EW)
    (rateEP : GEP = rE + j * AP + k * DP)
    (rateEL : GEL = rE + k * DL)
    (rateFV : GFV = rF - m * CV + n * DV)
    (rateFU : GFU = rF - m * CU)
    {wU wV wW wL wP : ℝ}
    (hwU : 0 < wU) (hwV : 0 < wV) (hwW : 0 < wW) (hwL : 0 < wL) (hwP : 0 < wP)
    (massA : wL * GAL ≤ wV * (-GAV))
    (massC : wW * GCW ≤ wP * (-GCP))
    (massD : wU * GDU ≤ wW * (-GDW))
    (massE : wP * GEP ≤ wL * (-GEL))
    (massF : wV * GFV ≤ wU * (-GFU)) : False := by
  have lowA : b * EU < GAL := by
    linarith only [eqAU, rateAL, hAU, mul_nonneg ha hDL, mul_nonneg hc hFL.le]
  have highA : -GAV < b * (EV - EU) := by
    linarith only [eqAU, rateAV, hAU, mul_nonneg ha hDV.le]
  have boundA := cancel_gain hwL hwV hb lowA highA massA
  have delta : 0 < EV - EU := by
    apply lt_of_mul_lt_mul_left _ hwV.le
    rw [mul_zero]
    exact (mul_pos hwL hEU).trans boundA
  have hEV : 0 < EV := hEU.trans (sub_pos.mp delta)
  have cGap : CU < CV := by linarith only [eqCU, eqCV, mul_pos hf delta]
  have hCV := hCU.trans cGap

  have lowC : f * (EW - EV) < GCW := by
    linarith only [eqCV, rateCW, hCV, mul_nonneg he hBW, mul_nonneg hg hFW.le]
  have highC : -GCP < f * EU := by
    linarith only [eqCU, rateCP, hCU, mul_nonneg he hBP, mul_nonneg hg hFP]
  have boundC := cancel_gain hwW hwP hf lowC highC massC

  have lowD : DV < GDU := by
    linarith only [eqDV, rateDU, mul_lt_mul_of_pos_left cGap hh, mul_pos hi delta]
  have highD : -GDW < i * (EW - EV) := by
    linarith only [eqDV, rateDW, hDV, mul_pos hh hCV]
  have boundD : wU * DV < wW * (i * (EW - EV)) :=
    ((mul_lt_mul_of_pos_left lowD hwU).trans_le massD).trans (mul_lt_mul_of_pos_left highD hwW)

  have lowE : k * (h * CV) < GEP := by
    have gap : DP - DV = h * CV + i * EV := by linarith only [eqDV, eqDP]
    have scaled : k * (DP - DV) = k * (h * CV + i * EV) := congrArg (fun x => k * x) gap
    linarith only [eqEV, rateEP, scaled, hEV, mul_nonneg hj hAP, mul_pos hk (mul_pos hi hEV)]
  have highE : -GEL < k * (DV - DL) := by linarith only [eqEV, rateEL, hEV]
  have boundE := cancel_gain hwP hwL hk lowE highE massE
  have dGap : 0 < DV - DL := by
    apply lt_of_mul_lt_mul_left _ hwL.le
    rw [mul_zero]
    exact (mul_pos hwP (mul_pos hh hCV)).trans boundE

  have cLift : i * EV < h * (CL - CV) := by linarith only [eqDL, eqDV, dGap]
  have lowF : m * (CL - CV) < GFV := by
    linarith only [eqFL, rateFV, hFL, mul_nonneg hn dGap.le]
  have highF : -GFU < m * CU := by
    linarith only [eqFW, rateFU, hFW, mul_nonneg hl hBW]
  have boundF : wV * (i * EV) < wU * (h * CU) := by
    have aux := cancel_gain hwV hwU hm lowF highF massF
    linarith only [mul_lt_mul_of_pos_left cLift hwV, mul_lt_mul_of_pos_left aux hh]

  -- Use EV - EU < EV and h * CU < h * CV to make the five bounds telescope.
  have closeA := boundA.trans (mul_lt_mul_of_pos_left (sub_lt_self EV hEU) hwV)
  have closeE : wP * (h * CU) < wL * DV :=
    ((mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left cGap hh) hwP).trans boundE).trans_le
      (mul_le_mul_of_nonneg_left (sub_le_self DV hDL) hwL.le)
  linarith only [mul_lt_mul_of_pos_right closeA (mul_pos hi hDV),
    mul_lt_mul_of_pos_right boundC (mul_pos hi (mul_pos hh hCU)),
    mul_lt_mul_of_pos_right boundD (mul_pos hh hCU),
    mul_lt_mul_of_pos_right closeE (mul_pos hi hEU),
    mul_lt_mul_of_pos_right boundF hDV]

open Lean Elab Command in
run_cmd do
  for decl in #[``excludes] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Joint60Ratios
