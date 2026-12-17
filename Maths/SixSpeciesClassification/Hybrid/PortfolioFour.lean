import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

/-! Point 2028, group 4 (37, 38, 44, 52). Reduced scalar obstruction.
The weights are normalized by the relevant Schur diagonal entries. We allow
absent interactions, absent weights and a missing second coordinate. -/
namespace Maths.SixSpeciesClassification.Hybrid.PortfolioFour

set_option maxHeartbeats 4000000

private theorem right_pos
    {a b i j e l m c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (he : 0 ≤ e) (hl : 0 ≤ l) (hm : 0 ≤ m) (hc : 0 ≤ c) (hd : 0 ≤ d)
    {x0 x1 x3 x4 y0 y1 y3 y4 w0 w3 w4 Q R : ℝ}
    (hx0 : 0 ≤ x0) (hz : x0 = 0 → b = 0) (hx1 : 0 ≤ x1)
    (hx3 : 0 < x3) (hx4 : 0 < x4)
    (hw0 : 0 ≤ w0) (hw3 : 0 ≤ w3) (hw4 : 0 ≤ w4)
    (hs : w0 + w3 + w4 ≤ 1)
    (eqQ : Q = -a*x0 + b*x1 + i*x3 - j*x4)
    (eqR : R = -a*y0 + b*y1 + i*y3 - j*y4)
    (eq0 : (1+e*a)*(x0-y0) = w0*(x0 + c*x3 - d*x4 - e*Q))
    (eq3 : (1+l*i)*(x3-y3) = w3*(x3 + l*Q))
    (eq4 : (1+m*j)*(x4-y4) = w4*(x4 - m*Q))
    (r0 : y0 + c*y3 - d*y4 - e*R ≤ 0)
    (r3 : y3 + l*R ≤ 0) : 0 < y4 := by
  by_contra! hy4
  have hA : 0 < 1+e*a := by positivity
  have hB : 0 < 1+l*i := by positivity
  have hC : 0 < 1+m*j := by positivity
  have hdiff : 0 < x4-y4 := sub_pos.mpr (hy4.trans_lt hx4)
  have hw4p : 0 < w4 := by
    rcases hw4.eq_or_lt with h|h
    · rw [← h, zero_mul] at eq4
      exact ((mul_pos hC hdiff).ne eq4.symm).elim
    · exact h
  have hsmall : w3*(l*Q) ≤ 0 := by
    rcases hw3.eq_or_lt with h|h
    · rw [← h, zero_mul]
    have hQ : Q ≤ 0 := by
      by_contra! hn
      have hw : w4 < 1 := by linarith only [hs, hw0, h]
      linarith only [eq4, mul_nonneg (mul_nonneg hm hj) hdiff.le,
        mul_nonneg hw4 (mul_nonneg hm hn.le), mul_lt_mul_of_pos_right hw hx4, hy4]
    exact mul_nonpos_of_nonneg_of_nonpos hw3 (mul_nonpos_of_nonneg_of_nonpos hl hQ)
  have lower : (1-w3)*x3 ≤ y3 := by
    apply le_of_mul_le_mul_left _ hB
    linarith only [eq3, hsmall, mul_nonneg hw3 (mul_nonneg (mul_nonneg hl hi) hx3.le)]
  have hy3 := lt_of_lt_of_le (mul_pos (show 0 < 1-w3 by linarith only [hs, hw0, hw4p]) hx3) lower
  have h03 : w0*x3 ≤ y3 :=
    (mul_le_mul_of_nonneg_right (by linarith only [hs, hw4] : w0 ≤ 1-w3) hx3.le).trans lower
  have hR : R < 0 := by
    by_contra! h
    linarith only [r3, hy3, mul_nonneg hl h]
  have h0 : y0 + c*y3 ≤ 0 := by
    linarith only [r0, mul_nonpos_of_nonneg_of_nonpos hd hy4,
      mul_nonpos_of_nonneg_of_nonpos he hR.le]
  have hy0 : y0 ≤ 0 := by linarith only [h0, mul_nonneg hc hy3.le]
  have hx0p : 0 < x0 := by
    rcases hx0.eq_or_lt with h|h
    · rw [hz h.symm, zero_mul] at eqR
      linarith only [eqR, hR, mul_nonpos_of_nonneg_of_nonpos ha hy0,
        mul_nonneg hi hy3.le, mul_nonpos_of_nonneg_of_nonpos hj hy4]
    · exact h
  have hw : w0+w4 ≤ 1 := by linarith only [hs, hw3]
  -- Two bounds in opposite directions. Keep the diagonal 1 in both.
  have first : (1+e*a)*(w4*x0) ≤ e*j*(w0*x4) := by
    have bound : w0*(x0 + c*x3 - d*x4 - e*Q) ≤ w0*((1+e*a)*x0 + c*x3 + e*j*x4) := by
      apply mul_le_mul_of_nonneg_left _ hw0
      rw [eqQ]
      linarith only [mul_nonneg hd hx4.le, mul_nonneg he (mul_nonneg hb hx1),
        mul_nonneg he (mul_nonneg hi hx3.le)]
    linarith only [eq0, bound, mul_le_mul_of_nonneg_left hw (mul_nonneg hA.le hx0),
      mul_le_mul_of_nonneg_left h03 hc, h0, mul_nonpos_of_nonneg_of_nonpos (mul_nonneg he ha) hy0]
  have second : (1+m*j)*(w0*x4) ≤ m*a*(w4*x0) := by
    have bound : w4*(x4 - m*Q) ≤ w4*((1+m*j)*x4 + m*a*x0) := by
      apply mul_le_mul_of_nonneg_left _ hw4
      rw [eqQ]
      linarith only [mul_nonneg hm (mul_nonneg hb hx1), mul_nonneg hm (mul_nonneg hi hx3.le)]
    linarith only [eq4, bound, mul_le_mul_of_nonneg_left hw (mul_nonneg hC.le hx4.le),
      mul_nonpos_of_nonneg_of_nonpos hC.le hy4]
  have hlt : a*(w4*x0) < j*(w0*x4) := by
    by_contra! h
    linarith only [first, mul_pos hw4p hx0p, mul_le_mul_of_nonneg_left h he]
  have hY : w0*x4 ≤ 0 := by linarith only [second, mul_le_mul_of_nonneg_left hlt.le hm]
  exact (not_lt.mpr ((mul_nonpos_of_nonneg_of_nonpos hj hY).trans
    (mul_nonneg ha (mul_nonneg hw4 hx0)))) hlt

theorem reduced
    {a b i j e h l m c d f g : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (he : 0 ≤ e) (hh : 0 ≤ h) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 ≤ f) (hg : 0 ≤ g)
    {x0 x1 x3 x4 y0 y1 y3 y4 w0 w1 w3 w4 Q R : ℝ}
    (hx0 : 0 < x0) (hx1 : 0 ≤ x1) (hz : x1 = 0 → a = 0)
    (hx3 : 0 < x3) (hx4 : 0 < x4)
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw3 : 0 ≤ w3) (hw4 : 0 ≤ w4)
    (hs : w0 + w1 + w3 + w4 = 1)
    (eqQ : Q = -a*x0 + b*x1 + i*x3 - j*x4)
    (eqR : R = -a*y0 + b*y1 + i*y3 - j*y4)
    (eq0 : (1+e*a)*(x0-y0) = w0*(x0 + c*x3 - d*x4 - e*Q))
    (eq1 : (1+h*b)*(x1-y1) = w1*(x1 + f*x4 - g*x3 + h*Q))
    (eq3 : (1+l*i)*(x3-y3) = w3*(x3 + l*Q))
    (eq4 : (1+m*j)*(x4-y4) = w4*(x4 - m*Q))
    (r0 : y0 + c*y3 - d*y4 - e*R ≤ 0)
    (r1 : y1 + f*y4 - g*y3 + h*R ≤ 0)
    (r3 : y3 + l*R ≤ 0) (r4 : y4 - m*R ≤ 0) : False := by
  have hy4 := right_pos ha hb hi hj he hl hm hc hd hx0.le
    (fun h => (hx0.ne' h).elim) hx1 hx3 hx4 hw0 hw3 hw4
    (by linarith only [hs, hw1]) eqQ eqR eq0 eq3 eq4 r0 r3
  have hy3 := right_pos (Q := -Q) (R := -R) (y0 := y1) (y1 := y0) (y3 := y4) (y4 := y3)
    hb ha hj hi hh hm hl hf hg hx1 hz hx0.le hx4 hx3 hw1 hw4 hw3
    (by linarith only [hs, hw0]) (by linarith only [eqQ]) (by linarith only [eqR])
    (by linarith only [eq1]) (by linarith only [eq4]) (by linarith only [eq3])
    (by linarith only [r1]) (by linarith only [r4])
  rcases le_total 0 R with hr|hr
  · linarith only [r3, hy3, mul_nonneg hl hr]
  · linarith only [r4, hy4, mul_nonpos_of_nonneg_of_nonpos hm hr]

open Lean Elab Command in
run_cmd do
  for decl in #[``reduced] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.PortfolioFour
