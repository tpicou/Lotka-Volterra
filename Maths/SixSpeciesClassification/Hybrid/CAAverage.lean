import Maths.SixSpeciesClassification.Hybrid.CARows

/-! Affine mixing preserves the resident equations. Mean F is supported on
the first pair, and mean A is supported on the second. -/
namespace Maths.SixSpeciesClassification.Hybrid.CA
open Joint60Support (Species)
open Joint60Support.Species
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option Elab.async false


section
variable {a b x y z r : ℝ}

theorem mix_le (ha : 0 < a) (hb : 0 ≤ b) (e : (a+b)*z = a*x + b*y)
    (hx : x ≤ r) (hy : 0 < b → y ≤ r) : z ≤ r := by
  have m : b*y ≤ b*r := by
    rcases hb.eq_or_lt with h|h
    · rw [← h, zero_mul, zero_mul]
    exact mul_le_mul_of_nonneg_left (hy h) hb
  apply le_of_not_gt
  intro h
  have q := mul_lt_mul_of_pos_left h (add_pos_of_pos_of_nonneg ha hb)
  linarith only [q,e,m,mul_le_mul_of_nonneg_left hx ha.le]

theorem mix_nonneg (ha : 0 < a) (hb : 0 ≤ b) (e : (a+b)*z = a*x + b*y)
    (hx : 0 ≤ x) (hy : 0 < b → 0 ≤ y) : 0 ≤ z := by
  have m : 0 ≤ b*y := by
    rcases hb.eq_or_lt with h|h
    · rw [← h, zero_mul]
    exact mul_nonneg hb (hy h)
  apply le_of_not_gt
  intro h
  linarith only [mul_neg_of_pos_of_neg (add_pos_of_pos_of_nonneg ha hb) h,
    e,m,mul_nonneg ha.le hx]

theorem mix_pos (ha : 0 < a) (hb : 0 ≤ b) (e : (a+b)*z = a*x + b*y)
    (hx : 0 < x) (hy : 0 < b → 0 ≤ y) : 0 < z := by
  have m : 0 ≤ b*y := by
    rcases hb.eq_or_lt with h|h
    · rw [← h, zero_mul]
    exact mul_nonneg hb (hy h)
  apply lt_of_mul_lt_mul_left _ (add_nonneg ha.le hb)
  rw [mul_zero,e]
  exact add_pos_of_pos_of_nonneg (mul_pos ha hx) m

theorem mix_zero (ha : 0 < a) (hb : 0 ≤ b) (e : (a+b)*z = a*x + b*y)
    (hx : x = 0) (hy : 0 < b → y = 0) : z = 0 :=
  le_antisymm (mix_le ha hb e hx.le (fun h => (hy h).le))
    (mix_nonneg ha hb e hx.ge (fun h => (hy h).ge))
end

structure Upper (p : Parameters) (x : Pop) : Prop where
  B0 : x B = 0
  Cpos : 0 < x C
  Dnonneg : 0 ≤ x D
  Epos : 0 < x E
  ra : rate p x A = 0
  rb : rate p x B ≤ 0
  rc : rate p x C = 0
  rd : 0 < rate p x D
  re : rate p x E = 0
  rf : rate p x F ≤ 0

structure Terminal (p : Parameters) (x : Pop) : Prop where
  Bpos : 0 < x B
  ra : rate p x A ≤ 0
  rb : rate p x B = 0
  rc : 0 < rate p x C
  rd : rate p x D ≤ 0
  re : rate p x E = 0

namespace Occupation

variable {p : Parameters} {s l u v h j : Pop} {ws wl wu wv wh wj : ℝ}

theorem upper_pos (o : Occupation p s l u v h j ws wl wu wv wh wj) :
    0 < wu + wv := add_pos_of_pos_of_nonneg o.pu o.pv

theorem terminal_pos (o : Occupation p s l u v h j ws wl wu wv wh wj) :
    0 < wh + wj := add_pos_of_pos_of_nonneg o.ph o.pj

theorem reduce_mean (o : Occupation p s l u v h j ws wl wu wv wh wj)
    (i : Species) : ws * rate p s i + wl * rate p l i +
      (wu + wv) * rate p (blend wu wv u v) i +
      (wh + wj) * rate p (blend wh wj h j) i ≤ 0 := by
  rw [blend_rate o.upper_pos, blend_rate o.terminal_pos]
  linarith only [o.mean i]

theorem upper (o : Occupation p s l u v h j ws wl wu wv wh wj) :
    Upper p (blend wu wv u v) := by
  have mix (i : Species) := blend_pop (x := u) (y := v) o.upper_pos i
  have eq (i : Species) := blend_rate (x := u) (y := v) o.upper_pos p i
  refine ⟨mix_zero o.pu o.pv (mix B) o.uB (fun h => (o.vrow h).B0),
    mix_pos o.pu o.pv (mix C) o.uC (fun h => (o.vrow h).Cpos.le),
    mix_nonneg o.pu o.pv (mix D) o.uD (fun h => (o.vrow h).Dnonneg),
    mix_pos o.pu o.pv (mix E) o.uE (fun h => (o.vrow h).Epos.le),
    mix_zero o.pu o.pv (eq A) o.ua (fun h => (o.vrow h).ra),
    mix_le o.pu o.pv (eq B) o.ub (fun h => (o.vrow h).rb),
    mix_zero o.pu o.pv (eq C) o.uc (fun h => (o.vrow h).rc),
    mix_pos o.pu o.pv (eq D) o.ud (fun h => (o.vrow h).rd.ge),
    mix_zero o.pu o.pv (eq E) o.ue (fun h => (o.vrow h).re),?_⟩
  have f := o.reduce_mean F
  have z := mix_zero o.ph o.pj
    (blend_rate (x := h) (y := j) o.terminal_pos p F) o.hf (fun a => (o.jrow a).rf)
  rw [o.sf,o.lf,z] at f
  apply le_of_not_gt
  intro a
  linarith only [f,mul_pos o.upper_pos a]

theorem terminal (o : Occupation p s l u v h j ws wl wu wv wh wj) :
    Terminal p (blend wh wj h j) := by
  have eq (i : Species) := blend_rate (x := h) (y := j) o.terminal_pos p i
  refine ⟨mix_pos o.ph o.pj (blend_pop o.terminal_pos B) o.hB (fun a => (o.jrow a).Bpos.le),
    ?_,mix_zero o.ph o.pj (eq B) o.hb (fun a => (o.jrow a).rb),
    mix_pos o.ph o.pj (eq C) o.hc (fun a => (o.jrow a).rc.ge),
    mix_le o.ph o.pj (eq D) o.hd (fun a => (o.jrow a).rd),
    mix_zero o.ph o.pj (eq E) o.he (fun a => (o.jrow a).re)⟩
  have f := o.reduce_mean A
  rw [o.sa,o.la,o.upper.ra] at f
  apply le_of_not_gt
  intro a
  linarith only [f,mul_pos o.terminal_pos a]

end Occupation

open Lean Elab Command in
run_cmd do
  for decl in #[``mix_le, ``mix_nonneg, ``mix_pos, ``mix_zero, ``Occupation.upper_pos, ``Occupation.terminal_pos, ``Occupation.reduce_mean, ``Occupation.upper, ``Occupation.terminal] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.CA
