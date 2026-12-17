import Maths.SixSpeciesClassification.Hybrid.CAFirst

namespace Maths.SixSpeciesClassification.Hybrid.CA
open Joint60Support (Species)
open Joint60Support.Species
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option Elab.async false

variable {p : Parameters} {s l u z : Pop} {ws wl wu wz : ℝ}

/-- Four positive masses cancel in cyclic order. -/
theorem loss_bound (c : Cycle p s l u z) (m : Mass p s l u z ws wl wu wz) :
    rate p s E * rate p l B * (rate p u D * rate p z C) ≤
      (-rate p u B) * (-rate p s C) * ((-rate p l E) * (-rate p z D)) := by
  have ab := mul_le_mul m.me m.mb (mul_pos m.pl c.lb).le
    (mul_nonneg m.pl.le (neg_nonneg.mpr c.le))
  have cd := mul_le_mul m.md m.mc (mul_pos m.pz c.zc).le
    (mul_nonneg m.pz.le (neg_nonneg.mpr c.zd))
  have h := mul_le_mul ab cd
    (mul_pos (mul_pos m.pu c.ud) (mul_pos m.pz c.zc)).le
    (mul_nonneg (mul_nonneg m.pl.le (neg_nonneg.mpr c.le))
      (mul_nonneg m.pu.le (neg_nonneg.mpr c.ub)))
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos m.ps m.pl) (mul_pos m.pu m.pz))
  linarith only [h]

/-- Only the strict comparison on the E and B side is needed. The rate
inequalities themselves force the nonzero coefficients used for cancellation. -/
theorem strict_pair (c : Cycle p s l u z) :
    (1 + p.j * p.b) * ((-rate p u B) * (-rate p s C)) <
      p.f * (rate p s E * rate p l B) := by
  have gp : 0 < p.g := pos_of_mul_pos_left
    (lt_of_le_of_lt (mul_nonneg p.hd (neg_nonneg.mpr c.sc)) (b_compare c)) c.lb.le
  have k : 0 ≤ 1 + p.j * p.b := add_nonneg zero_le_one (mul_nonneg p.hj p.hb)
  have h := mul_lt_mul_of_pos_right (e_compare c) (mul_pos gp c.lb)
  have b := mul_le_mul_of_nonneg_left (b_compare c).le
    (mul_nonneg (mul_nonneg k gp.le) (neg_nonneg.mpr c.ub))
  apply lt_of_mul_lt_mul_left _ (mul_nonneg p.hd gp.le)
  linarith only [h,b]

theorem four_impossible (c : Cycle p s l u z) (m : Mass p s l u z ws wl wu wz)
    (ja : 0 < p.j * p.a) (pb : 0 < p.p * p.b)
    (d : (p.j * p.a) * rate p u D ≥ (p.h + p.p * p.a) * (-rate p l E))
    (e : (p.p * p.b) * rate p z C ≥ p.f * (-rate p z D)) : False := by
  have k : 0 ≤ 1 + p.j * p.b := add_nonneg zero_le_one (mul_nonneg p.hj p.hb)
  have b := mul_pos c.se c.lb
  have a := mul_pos c.ud c.zc
  have x := mul_nonneg (neg_nonneg.mpr c.ub) (neg_nonneg.mpr c.sc)
  have y := mul_nonneg (neg_nonneg.mpr c.le) (neg_nonneg.mpr c.zd)
  have fp := pos_of_mul_pos_left (lt_of_le_of_lt (mul_nonneg k x) (strict_pair c)) b.le
  have h1 := mul_lt_mul_of_pos_right (strict_pair c) (mul_pos (mul_pos ja pb) a)
  have h2 := mul_le_mul_of_nonneg_left
    (mul_le_mul d e (mul_nonneg p.hf (neg_nonneg.mpr c.zd)) (mul_pos ja c.ud).le)
    (mul_nonneg k x)
  have h3 := mul_le_mul_of_nonneg_left (loss_bound c m)
    (mul_nonneg (mul_nonneg ja.le pb.le) fp.le)
  have h4 := mul_nonneg (param_gap p) (mul_nonneg fp.le (mul_nonneg x y))
  linarith only [h1,h2,h3,h4]

open Lean Elab Command in
run_cmd do
  for decl in #[``loss_bound, ``strict_pair, ``four_impossible] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.CA
