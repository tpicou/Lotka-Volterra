import Maths.SixSpeciesClassification.Hybrid.CAAverage

/-! The B and F equations put J below the first average in C.
When H carries D, its population is at most h times the C population at J.
These two facts imply the cap after averaging, including at zero gains. -/
namespace Maths.SixSpeciesClassification.Hybrid.CA
open Joint60Support (Species)
open Joint60Support.Species
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option Elab.async false


variable {p : Parameters} {s l u v h j : Pop} {ws wl wu wv wh wj : ℝ}

theorem j_below {x : Pop} (a : Upper p x) (r : JRow p j) : j C < x C := by
  have f : x F < j F := by
    have ub := a.rb
    have jb := r.rb
    simp only [rate, a.B0] at ub jb
    apply lt_of_mul_lt_mul_left _ p.hd
    linarith only [ub,jb,r.Bpos]
  have uf := a.rf
  have jf := r.rf
  simp only [rate, a.B0, r.D0] at uf jf
  apply lt_of_mul_lt_mul_left _ p.hm
  linarith only [uf,jf,f,mul_nonneg p.hl r.Bpos.le,mul_nonneg p.hn a.Dnonneg]

namespace Occupation

theorem cap (o : Occupation p s l u v h j ws wl wu wv wh wj) :
    blend wh wj h j C ≤ blend wu wv u v C ∧
    blend wh wj h j D + p.h * blend wh wj h j C ≤ p.h * blend wu wv u v C := by
  have b (w : 0 < wj) := j_below o.upper (o.jrow w)
  have upper : h D ≤ p.h * blend wu wv u v C := by
    rcases o.hD with hd | ⟨ha,hd,w⟩
    · rw [hd]
      exact mul_nonneg p.hh o.upper.Cpos.le
    have a := (o.jrow w).A0
    have e := (o.jrow w).D0
    have jd := (o.jrow w).rd
    simp only [rate, ha, o.hC, a, e] at jd hd
    linarith only [jd,hd,mul_le_mul_of_nonneg_left (b w).le p.hh]
  have c := blend_pop (x := h) (y := j) o.terminal_pos C
  have d := blend_pop (x := h) (y := j) o.terminal_pos D
  refine ⟨mix_le o.ph o.pj c (o.hC.le.trans o.upper.Cpos.le) (fun w => (b w).le),?_⟩
  have z : (wh + wj) * (blend wh wj h j D + p.h * blend wh wj h j C) =
      wh * (h D + p.h * h C) + wj * (j D + p.h * j C) := by
    linarith only [d,congrArg (fun t : ℝ => p.h * t) c]
  apply mix_le o.ph o.pj z
  · rw [o.hC, mul_zero, add_zero]
    exact upper
  intro w
  rw [(o.jrow w).D0, zero_add]
  exact mul_le_mul_of_nonneg_left (b w).le p.hh

theorem cycle_mass (o : Occupation p s l u v h j ws wl wu wv wh wj) :
    Cycle p s l (blend wu wv u v) (blend wh wj h j) ∧
    Mass p s l (blend wu wv u v) (blend wh wj h j) ws wl (wu + wv) (wh + wj) := by
  have a := o.upper
  have b := o.terminal
  refine ⟨⟨o.sB,o.sC,o.sE,o.sa,o.sb,o.sc,o.sd,o.se,
    o.lB,o.lC,o.lE,o.la,o.lb,o.lc,o.ld,o.le,o.lf,
    a.B0,a.Cpos,a.Dnonneg,a.Epos,a.ra,a.rb,a.rc,a.rd,a.re,a.rf,
    b.Bpos,b.ra,b.rb,b.rc,b.rd,o.cap.1,o.cap.2⟩,
    o.ps,o.pl,o.upper_pos,o.terminal_pos,?_,?_,?_,?_⟩
  · have m := o.reduce_mean E
    rw [a.re,b.re] at m
    linarith only [m]
  · have m := o.reduce_mean B
    rw [o.sb,b.rb] at m
    linarith only [m]
  · have m := o.reduce_mean D
    rw [o.sd,o.ld] at m
    linarith only [m]
  · have m := o.reduce_mean C
    rw [o.lc,a.rc] at m
    linarith only [m]

end Occupation

open Lean Elab Command in
run_cmd do
  for decl in #[``j_below, ``Occupation.cap, ``Occupation.cycle_mass] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.CA
