import Maths.SixSpeciesClassification.Hybrid.Opt1745WeightSigns

/-! Comparing faces 22 and 38 at point 1745 and eliminating the remaining weights. -/
namespace Maths.SixSpeciesClassification.Hybrid.Opt1745.Weight
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

variable {p : Params} {w : ℕ → ℝ} {x : ℕ → Pop}

/-- The key estimate for the extra loss at 38. The product on the left is
the numerator of K times L. The comparison requires no division by a₄₂. -/
theorem compareLoss (h : Faces p w x) (s : Signs p x) (a : 0 < w 22)
    (l22 : p.G (x 22) 5 < 0) :
    (-p.G (x 35) 4)*(-p.G (x 22) 5) < p.G (x 38) 4*(p.a52*p.a21*(1 - x 38 1)) := by
  have a0 := h.absent 22 (by decide +kernel) 0 rfl
  have a3 := h.absent 22 (by decide +kernel) 3 rfl
  have a5 := h.absent 22 (by decide +kernel) 5 rfl
  have b0 := h.absent 38 (by decide +kernel) 0 rfl
  have b3 := h.absent 38 (by decide +kernel) 3 rfl
  have b4 := h.absent 38 (by decide +kernel) 4 rfl
  have r2 : p.g2 (x 22) = 0 := h.resident 22 (by decide +kernel) 2 rfl
  have r4 : p.g4 (x 22) = 0 := h.resident 22 (by decide +kernel) 4 rfl
  have m2 : p.g2 (x 38) = 0 := h.resident 38 (by decide +kernel) 2 rfl
  have m5 : p.g5 (x 38) = 0 := h.resident 38 (by decide +kernel) 5 rfl
  rw [Params.g2, a0, a5] at r2
  rw [Params.g4, a3] at r4
  rw [Params.g2, b0] at m2
  rw [Params.g5, b0, b3, b4] at m5
  have e4 := h.feasible 22 (by decide +kernel) a 4 rfl
  have loss : -p.G (x 22) 5 < p.a52*(x 22 2 - x 38 2) := by
    change -p.g5 (x 22) < _
    rw [Params.g5, a0, a3, a5]
    linarith only [m5, s.X, mul_le_mul_of_nonneg_left e4.le p.h54]
  have gap := pos_of_mul_pos_right ((neg_pos.mpr l22).trans loss) p.h52
  have bound : x 22 2 - x 38 2 ≤ p.a21*(x 38 1 - x 22 1) := by
    linarith only [r2, m2, p.h25, mul_nonpos_of_nonneg_of_nonpos p.h25 s.X.le]
  have left : -p.G (x 22) 5 ≤ p.a52*p.a21*(x 38 1 - x 22 1) := by
    linarith only [loss, mul_le_mul_of_nonneg_left bound p.h52]
  have right : p.a41*(x 38 1 - x 22 1) < p.G (x 38) 4 := by
    change _ < p.g4 (x 38)
    rw [Params.g4, b3, b4]
    linarith only [r4, e4, mul_nonneg p.h42 gap.le]
  have coeff : -p.G (x 35) 4 < p.a41*(1 - x 38 1) := by
    change -p.g4 (x 35) < _
    rw [Params.g4, h.absent 35 (by decide +kernel) 4 rfl,
      h.absent 35 (by decide +kernel) 2 rfl, h.absent 35 (by decide +kernel) 3 rfl]
    linarith only [s.HC, p.h43, mul_le_mul_of_nonneg_left s.tq p.h41]
  have nn := sub_nonneg.mpr (s.tq.trans s.q.le)
  linarith only [mul_lt_mul_of_pos_right coeff (neg_pos.mpr l22),
    mul_le_mul_of_nonneg_left left (mul_nonneg p.h41 nn),
    mul_le_mul_of_nonneg_right right.le (mul_nonneg (mul_nonneg p.h52 p.h21) nn)]

/-- Write r and s for the loss at 35 and gain at 38 in species 4. Here
V = -w₃₈ x₅³⁸ and T = -w₅₆ x₅⁵⁶. The four mean inequalities reduce the
contradiction to one comparison for each of masks 28 and 29. -/
theorem balance {u b L r s g28 g29 w22 w28 w29 V T : ℝ}
    (hu : 0 < u) (hb : 1 < b) (hL : 0 < L) (hr : 0 < r) (hs : 0 < s)
    (x : 0 ≤ w28) (y : 0 ≤ w29)
    (kg28 : r*L ≤ s*g28) (kg29 : r*L ≤ s*g29) (rate : u*b*L ≤ (b+u)*g29)
    (m0 : (1+u)*(w22+w28) ≤ u*(V+T))
    (m1 : b*T < (b-1)*(w28+w29))
    (m4 : s*V ≤ r*T)
    (m5 : w28*g28 + w29*g29 ≤ w22*L) : False := by
  have bpos := one_pos.trans hb
  have sr := add_pos hs hr
  have factor := mul_pos (mul_pos (add_pos one_pos hu) bpos) hs
  have first : (1+u)*s*(w22+w28) ≤ u*(s+r)*T := by
    linarith only [mul_le_mul_of_nonneg_left m0 hs.le, mul_le_mul_of_nonneg_left m4 hu.le]
  have lower : (1+u)*b*s*L*(w22+w28) < u*(b-1)*(s+r)*L*(w28+w29) := by
    linarith only [mul_le_mul_of_nonneg_left first (mul_pos bpos hL).le,
      mul_lt_mul_of_pos_left m1 (mul_pos (mul_pos hu sr) hL)]
  have cap28 : u*(b-1)*(s+r)*L ≤ (1+u)*b*s*(L+g28) := by
    have coeff : u*(b-1) ≤ (1+u)*b := by linarith only [hu, bpos]
    linarith only [mul_le_mul_of_nonneg_right coeff (mul_pos sr hL).le,
      mul_le_mul_of_nonneg_left kg28 (mul_pos (add_pos one_pos hu) bpos).le]
  have cap29 : u*(b-1)*(s+r)*L ≤ (1+u)*b*s*g29 := by
    linarith only [mul_le_mul_of_nonneg_left rate hs.le,
      mul_le_mul_of_nonneg_left kg29 (mul_nonneg hu.le (sub_nonneg.mpr hb.le)),
      mul_pos (mul_pos hu hs) hL]
  linarith only [lower, mul_le_mul_of_nonneg_right cap28 x, mul_le_mul_of_nonneg_right cap29 y,
    mul_le_mul_of_nonneg_left m5 factor.le]

open Lean Elab Command in
run_cmd do
  for decl in #[``compareLoss, ``balance] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Opt1745.Weight
