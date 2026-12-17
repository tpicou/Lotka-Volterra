import Maths.SixSpeciesClassification.Hybrid.ADLaw

/-! Three comparisons on formal faces. Only the coordinates singled out in
the hypotheses need to be positive. No face needs to be occupied. -/
namespace Maths.SixSpeciesClassification.Hybrid.AD.Other
open Joint60Support (Species)
open Joint60Support.Species

set_option maxHeartbeats 1500000

/-- A gain on neither A nor B at DEF contradicts the positive equilibrium. -/
theorem def_face {p : Parameters} {u q : Species → ℝ}
    (hq : ∀ i, 0 < q i) (eq : ∀ i, rate p q i = 0)
    (ua : u A = 0) (ub : u B = 0) (uc : u C = 0)
    (ue : rate p u E = 0) (uf : rate p u F = 0)
    (a : rate p u A ≤ 0) (b : rate p u B ≤ 0) : False := by
  have qa := eq A
  have qb := eq B
  have qe := eq E
  have qf := eq F
  simp only [rate, ua, ub, uc, mul_zero, add_zero, sub_zero] at qa qb qe qf ue uf a b
  have eg : q E < u E := by
    apply lt_of_mul_lt_mul_left _ p.hb.le
    linarith only [qa, a, hq A]
  have dg : q D < u D := by
    apply lt_of_mul_lt_mul_left _ p.hk.le
    linarith only [ue, qe, eg, mul_pos p.hj (hq A), mul_pos p.ho (hq B)]
  have fg : q F < u F := by
    linarith only [uf, qf, mul_pos p.hl (hq B), mul_pos p.hm (hq C),
      mul_lt_mul_of_pos_left dg p.hn]
  linarith only [qb, b, hq B, mul_lt_mul_of_pos_left fg p.hd]

/-- The B gain on ACEF and a weak B sign on CDEF force a D gain on ACEF. -/
theorem pair {p : Parameters} {u v : Species → ℝ}
    (ua : 0 < u A) (ub : u B = 0) (ud : u D = 0)
    (va : v A = 0) (vb : v B = 0) (vd : 0 < v D)
    (uc : rate p u C = 0) (uf : rate p u F = 0)
    (vc : rate p v C = 0) (vf : rate p v F = 0) (vdr : rate p v D = 0)
    (bu : 0 < rate p u B) (bv : rate p v B ≤ 0) (du : rate p u D ≤ 0) :
    False := by
  simp only [rate, ub, ud, va, vb, mul_zero, add_zero, sub_zero] at uc uf vc vf vdr bu bv du
  have fg : v F < u F := by
    apply lt_of_mul_lt_mul_left _ p.hd.le
    linarith only [bu, bv]
  have cg : u C < v C := by
    apply lt_of_mul_lt_mul_left _ p.hm.le
    linarith only [uf, vf, fg, mul_pos p.hn vd]
  have eg : u E < v E := by
    apply lt_of_mul_lt_mul_left _ p.hf.le
    linarith only [uc, vc, cg, mul_lt_mul_of_pos_left fg p.hg]
  linarith only [du, vdr, vd, mul_pos p.hp ua, mul_lt_mul_of_pos_left cg p.hh,
    mul_lt_mul_of_pos_left eg p.hi]

/-- With the B signs reversed, compare ACEF and CDEF to BCF or BCEF.
The E population at the third face can have any sign. -/
theorem triple {p : Parameters} {u v z : Species → ℝ}
    (ua : 0 < u A) (ub : u B = 0) (ud : u D = 0)
    (va : v A = 0) (vb : v B = 0)
    (za : z A = 0) (zb : 0 < z B) (zd : z D = 0)
    (uar : rate p u A = 0) (uc : rate p u C = 0) (ue : rate p u E = 0)
    (uf : rate p u F = 0)
    (vc : rate p v C = 0) (vdr : rate p v D = 0) (ve : rate p v E = 0)
    (zbr : rate p z B = 0) (zf : rate p z F = 0)
    (bu : rate p u B ≤ 0) (av : rate p v A ≤ 0) (bv : 0 < rate p v B)
    (az : 0 < rate p z A) (dz : rate p z D ≤ 0) : False := by
  simp only [rate, ub, ud, va, vb, za, zd, mul_zero, add_zero, sub_zero] at uar uc ue uf vc vdr ve zbr zf bu av bv az dz
  have eg : u E < v E := by
    apply lt_of_mul_lt_mul_left _ p.hb.le
    linarith only [uar, ua, av]
  have vd : 0 < v D := by
    apply lt_of_mul_lt_mul_left _ p.hk.le
    linarith only [ue, ve, eg, mul_pos p.hj ua]
  have fg : u F < v F := by
    apply lt_of_mul_lt_mul_left _ p.hd.le
    linarith only [bu, bv]
  have cg : u C < v C := by
    linarith only [uc, vc, mul_lt_mul_of_pos_left eg p.hf, mul_lt_mul_of_pos_left fg p.hg]
  have zfg : u F < z F := by
    apply lt_of_mul_lt_mul_left _ p.hd.le
    linarith only [zbr, zb, bu]
  have zcg : z C < u C := by
    apply lt_of_mul_lt_mul_left _ p.hm.le
    linarith only [zf, uf, zfg, mul_pos p.hl zb]
  have zeg : z E < v E := by
    apply lt_of_mul_lt_mul_left _ p.hb.le
    linarith only [az, av]
  linarith only [dz, vdr, vd, mul_lt_mul_of_pos_left (zcg.trans cg) p.hh,
    mul_lt_mul_of_pos_left zeg p.hi]

open Lean Elab Command in
run_cmd do
  for decl in #[``def_face, ``pair, ``triple] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.AD.Other
