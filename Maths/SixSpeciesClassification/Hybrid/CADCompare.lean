import Maths.SixSpeciesClassification.Hybrid.CALaw

/-! Comparisons at the two conditional means for the C to A inhibition law.
No interaction is assumed to be nonzero. -/
namespace Maths.SixSpeciesClassification.Hybrid.CA
open Joint60Support.Species
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option Elab.async false

variable {p : Parameters} {s l u z : Pop}

private theorem caRightPos {x y : ℝ} (hx : 0 ≤ x) (h : 0 < x * y) : 0 < y := by
  by_contra hle
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hx (le_of_not_gt hle))) h

/-- The D and E rows first force the order on C. The F row then forces
the order on D. This also proves positivity of the product ja. -/
private theorem lowerD (h : Cycle p s l u z) :
    0 < p.j * p.a ∧
    (p.j * p.a) * rate p u D ≥ (p.h + p.p * p.a) * (-rate p l E) := by
  have fpos : 0 < l F - u F := by
    apply caRightPos p.hd
    have lb := h.lb
    have ub := h.ub
    simp only [rate, h.lB, h.uB] at lb ub
    linarith only [lb, ub]
  have aeq : l A - u A = -p.a * (l C - u C) + p.b * u E := by
    have la := h.la
    have ua := h.ua
    simp only [rate, h.lE] at la ua
    linarith only [la, ua]
  have drow : l D - u D =
      rate p u D - (p.h + p.p * p.a) * (l C - u C) + p.p * p.b * u E := by
    have ld := h.ld
    simp only [rate] at ld ⊢
    linarith only [ld, congrArg (fun x => p.p * x) aeq]
  have erow : p.j * p.a * (l C - u C) =
      (1 + p.j * p.b) * u E + (-rate p l E) + p.k * (l D - u D) + p.t * (l F - u F) := by
    have ue := h.ue
    simp only [rate, h.lE, h.lB, h.uB] at ue ⊢
    linarith only [ue, congrArg (fun x => p.j * x) aeq]
  have hn := add_nonneg p.hh (mul_nonneg p.hp p.ha)
  have jn := mul_nonneg p.hj p.ha
  have ke := mul_pos (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg p.hj p.hb)) h.uE
  have cmp (dd : 0 ≤ l D - u D) :
      (1 + p.j * p.b) * u E + (-rate p l E) ≤ p.j * p.a * (l C - u C) := by
    linarith only [erow, mul_nonneg p.hk dd, mul_nonneg p.ht fpos.le]
  have pos (dd : 0 ≤ l D - u D) : 0 < p.j * p.a * (l C - u C) :=
    lt_of_lt_of_le (add_pos_of_pos_of_nonneg ke (neg_nonneg.mpr h.le)) (cmp dd)
  have cpos : 0 < l C - u C := by
    by_contra bad
    have dge : 0 ≤ l D - u D := by
      linarith only [drow, h.ud, mul_nonpos_of_nonneg_of_nonpos hn (le_of_not_gt bad),
        mul_nonneg (mul_nonneg p.hp p.hb) h.uE.le]
    exact bad (caRightPos jn (pos dge))
  have dpos : 0 < l D - u D := by
    apply caRightPos p.hn
    have lf := h.lf
    have uf := h.uf
    simp only [rate, h.lB, h.uB] at lf uf
    linarith only [lf, uf, fpos, mul_nonneg p.hm cpos.le]
  constructor
  · apply caRightPos cpos.le
    rw [mul_comm]
    exact pos dpos.le
  · linarith only [mul_le_mul_of_nonneg_left (cmp dpos.le) hn,
      mul_nonneg (param_gap p) h.uE.le, mul_nonneg jn dpos.le,
      congrArg (fun x => (p.j * p.a) * x) drow]

theorem ja_pos (h : Cycle p s l u z) : 0 < p.j * p.a :=
  (lowerD h).1

theorem d_compare (h : Cycle p s l u z) :
    (p.j * p.a) * rate p u D ≥ (p.h + p.p * p.a) * (-rate p l E) :=
  (lowerD h).2

/-- The cap controls the effect of a D resident in the last mean.
The nonpositive A rate at that mean can only improve the inequality. -/
private theorem upperDLoss (h : Cycle p s l u z) :
    -rate p z D < p.p * p.b * (z E - u E) := by
  have za := h.za
  have ua := h.ua
  have ud := h.ud
  simp only [rate] at za ua ud ⊢
  linarith only [ud, h.uD, h.cap,
    mul_nonpos_of_nonneg_of_nonpos p.hp za, congrArg (fun x => p.p * x) ua,
    mul_nonneg (mul_nonneg p.hp p.ha) (sub_nonneg.mpr h.zC)]

theorem pb_pos (h : Cycle p s l u z) : 0 < p.p * p.b := by
  have hp : 0 < p.p * p.b * (z E - u E) :=
    lt_of_le_of_lt (neg_nonneg.mpr h.zd) (upperDLoss h)
  by_contra bad
  have eq := le_antisymm (le_of_not_gt bad) (mul_nonneg p.hp p.hb)
  rw [eq, zero_mul] at hp
  exact (lt_irrefl _) hp

theorem c_compare (h : Cycle p s l u z) :
    (p.p * p.b) * rate p z C ≥ p.f * (-rate p z D) := by
  have fpos : 0 < z F - u F := by
    apply caRightPos p.hd
    have zb := h.zb
    have ub := h.ub
    simp only [rate, h.uB] at zb ub
    linarith only [zb, ub, h.zB]
  have grow : p.f * (z E - u E) ≤ rate p z C := by
    have uc := h.uc
    simp only [rate, h.uB] at uc ⊢
    linarith only [uc, h.zC, mul_nonneg p.he h.zB.le, mul_nonneg p.hg fpos.le]
  linarith only [mul_le_mul_of_nonneg_left grow (pb_pos h).le,
    mul_le_mul_of_nonneg_left (upperDLoss h).le p.hf]

open Lean Elab Command in
run_cmd do
  for decl in #[``ja_pos, ``d_compare, ``pb_pos, ``c_compare] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.CA
