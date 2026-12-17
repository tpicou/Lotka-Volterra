import Maths.SixSpeciesClassification.Hybrid.CALaw

namespace Maths.SixSpeciesClassification.Hybrid.CA
open Joint60Support (Species)
open Joint60Support.Species
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option Elab.async false

variable {p : Parameters} {s l u z : Pop}

/-- The B resident at S forces a positive F gap, even when the B loss at U vanishes. -/
theorem sf_gap (c : Cycle p s l u z) :
    0 < p.d ∧ u F < s F ∧ -rate p u B < p.d * (s F - u F) := by
  have h : -rate p u B < p.d * (s F - u F) := by
    have e := c.sb
    simp only [rate, c.uB] at e ⊢
    linarith only [e,c.sB]
  have r := lt_of_le_of_lt (neg_nonneg.mpr c.ub) h
  exact ⟨pos_of_mul_pos_left r (pos_of_mul_pos_right r p.hd).le,
    sub_pos.mp (pos_of_mul_pos_right r p.hd), h⟩

theorem b_compare (c : Cycle p s l u z) :
    p.d * (-rate p s C) < p.g * rate p l B := by
  have hh := c.lc
  have b := c.sb
  simp only [rate,c.lB,c.lE] at hh
  simp only [rate] at b
  simp only [rate,c.sC,c.sE,c.lB]
  linarith only [congrArg (fun y : ℝ => p.d * y) hh,
    congrArg (fun y : ℝ => p.g * y) b, mul_pos (sf_gap c).1 c.lC,
    mul_nonneg p.hg c.sB.le, mul_nonneg p.hd (mul_nonneg p.he c.sB.le)]

theorem e_base (c : Cycle p s l u z) :
    (1 + p.j * p.b) * u E ≤ rate p s E := by
  have asu : p.a * u C + p.b * u E = s A - u A := by
    have a := c.sa
    have b := c.ua
    simp only [rate,c.sC,c.sE] at a b
    linarith only [a,b]
  have ds : u D < s D := by
    have a := c.sd
    have b := c.ud
    simp only [rate,c.sC] at a b
    have q : 0 ≤ s A - u A := asu ▸
      add_nonneg (mul_nonneg p.ha c.uC.le) (mul_nonneg p.hb c.uE.le)
    linarith only [a,b,mul_nonneg p.hp q,mul_nonneg p.hh c.uC.le]
  have e := c.ue
  simp only [rate,c.uB] at e
  simp only [rate,c.sE]
  linarith only [e,congrArg (fun y : ℝ => p.j * y) asu,
    mul_nonneg p.hj (mul_nonneg p.ha c.uC.le),mul_nonneg p.hk (sub_nonneg.mpr ds.le),
    mul_nonneg p.ht (sub_nonneg.mpr (sf_gap c).2.1.le),mul_nonneg p.ho c.sB.le]

theorem e_compare (c : Cycle p s l u z) :
    ((1 + p.j * p.b) * p.g) * (-rate p u B) < (p.d * p.f) * rate p s E := by
  have gap : p.g * (s F - u F) < p.f * u E := by
    have a := c.uc
    have b := c.sc
    simp only [rate,c.sC,c.sE,c.uB] at a b
    linarith only [a,b,c.uC,mul_nonneg p.he c.sB.le]
  have k : 0 < 1 + p.j * p.b := add_pos_of_pos_of_nonneg one_pos (mul_nonneg p.hj p.hb)
  have q : p.g * (-rate p u B) < p.d * (p.f * u E) := by
    linarith only [mul_le_mul_of_nonneg_left (sf_gap c).2.2.le p.hg,
      mul_lt_mul_of_pos_left gap (sf_gap c).1]
  linarith only [mul_lt_mul_of_pos_left q k,
    mul_le_mul_of_nonneg_left (e_base c) (mul_nonneg p.hd p.hf)]

open Lean Elab Command in
run_cmd do
  for decl in #[``sf_gap, ``b_compare, ``e_base, ``e_compare] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.CA
