import Maths.SixSpeciesClassification.Hybrid.NestedTable

namespace Maths.SixSpeciesClassification.Hybrid.Nested
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000
set_option Elab.async false

variable {p : Params} {w : ℕ → ℝ} {x : ℕ → Pop} {y z : Pop}

theorem on34 (o : Normal p) (t : F34 p y) : 0 < g0 p y := by
  have r := t.r1
  have l := t.r5
  simp only [g1,g5,t.x4,t.x2] at r l
  have ne : 0 < 1 + p.n * p.d := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg p.hn p.hd)
  have le : 0 ≤ 1 - y 5 := by
    apply nonneg_of_mul_nonneg_right _ ne
    linarith only [l,o.r5,congrArg (fun t : ℝ => p.n*t) r,
      congrArg (fun t : ℝ => p.n*t) o.r1,p.hv,p.hp,mul_nonneg p.hn p.hu]
  have a : 0 ≤ p.a * (y 1 - 1) := by
    rcases o.au with ha|hu
    · rw [ha,zero_mul]
    · have h : 0 ≤ y 1 - 1 := by
        rw [hu] at r
        have t1 := o.r1
        rw [hu] at t1
        linarith only [r,t1,mul_nonneg p.hd le]
      exact mul_nonneg p.ha h
  simp only [g0,t.x0,t.x4]
  linarith only [o.r0,p.hb,a,mul_nonneg p.hc le]

theorem on2734 (t : F27 p y) (d : F34 p z) : 0 < g5 p y := by
  have a := t.r1
  have b := d.r1
  have c := d.r5
  simp only [g1,g5,t.x2,t.x5,d.x2,d.x4] at a b c ⊢
  have k : 0 ≤ y 1 - z 1 := by
    linarith only [a,b,mul_nonneg p.hu t.x4.le,mul_nonneg p.hd d.x5.le]
  linarith only [c,d.x5,mul_nonneg p.hn k,mul_nonneg p.hp t.x4.le]

theorem compare23 (u : 0 < z 2) (u0 : z 0 = 0) (y0 : 0 < y 0) (y2 : y 2 = 0)
    (y5 : y 5 = 0) (z5 : z 5 = 0) (r : g2 p z = 0)
    (a : g3 p y = 0) (b : g3 p z = 0) (c : g4 p y = 0) (d : g4 p z = 0) :
    0 < g2 p y := by
  simp only [g2,g3,g4,y2,y5,z5,u0] at a b c d r ⊢
  have h : z 3 ≤ y 3 := by
    by_contra! bad
    have k : z 4 ≤ y 4 := by
      linarith only [c,d,mul_nonneg p.hj y0.le,mul_nonneg p.hk u.le,
        mul_le_mul_of_nonneg_left bad.le p.hl]
    linarith only [a,b,bad,mul_nonneg p.hf u.le,mul_le_mul_of_nonneg_left k p.hg]
  linarith only [r,u,mul_le_mul_of_nonneg_left h p.he]

theorem compare35 (uy : 0 < y 3) (ny : 0 ≤ y 2) (y5 : y 5 = 0) (z2 : z 2 = 0)
    (z3 : z 3 = 0) (uz : 0 < z 5) (a : g3 p y = 0)
    (b : g5 p z = 0) (one : z 4 < y 4 → z 1 ≤ y 1)
    (bad : g3 p z ≤ 0) : 0 < g5 p y := by
  simp only [g3,g5,y5,z2,z3] at a b bad ⊢
  have h : 0 < p.g * (y 4 - z 4) := by
    linarith only [a,bad,uy,mul_nonneg p.hf ny,mul_nonneg p.hh uz.le]
  have k := pos_of_mul_pos_right h p.hg
  linarith only [b,uz,mul_nonneg p.hp k.le,mul_nonneg p.hv ny,
    mul_le_mul_of_nonneg_left (one (sub_pos.mp k)) p.hn]

theorem compare05 (uy : 0 ≤ y 1) (ny : 0 < y 2) (y0 : y 0 = 0) (y5 : y 5 = 0)
    (z' : F49 p z) (bad : g0 p y ≤ 0) : 0 < g5 p y := by
  have a := z'.r0
  have b := z'.r5
  simp only [g0,g5,y0,y5,z'.x1,z'.x2] at a b bad ⊢
  have h : 0 < p.b * (y 4 - z 4) := by
    linarith only [a,bad,z'.x0,mul_nonneg p.ha uy,mul_nonneg p.hc z'.x5.le]
  linarith only [b,z'.x5,mul_nonneg p.hp (pos_of_mul_pos_right h p.hb).le,
    mul_nonneg p.hv ny.le,mul_nonneg p.hn uy]

theorem aligned (s : F28 p y) (t : F30 p z) :
    g0 p y ≤ g0 p z ∧ g5 p y ≤ g5 p z := by
  have a := s.r2
  have b := t.r2
  have c := s.r3
  have d := t.r3
  have f := s.r4
  have k := t.r4
  simp only [g2,g3,g4,s.x0,s.x5,t.x0,t.x5] at a b c d f k
  have q : y 3 = z 3 := by
    have ne : 0 < 1 + (p.f + p.g * p.k) * p.e + p.g * p.l :=
      add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg (add_nonneg p.hf (mul_nonneg p.hg p.hk)) p.he)) (mul_nonneg p.hg p.hl)
    apply mul_left_cancel₀ ne.ne'
    linarith only [c,d,congrArg (fun t : ℝ => p.g*t) f,congrArg (fun t : ℝ => p.g*t) k,
      congrArg (fun t : ℝ => (p.f+p.g*p.k)*t) a,congrArg (fun t : ℝ => (p.f+p.g*p.k)*t) b]
  have r : y 2 = z 2 := by rw [q] at a; linarith only [a,b]
  have u : y 4 = z 4 := by rw [q,r] at f; linarith only [f,k]
  simp only [g0,g5,s.x0,s.x1,s.x5,t.x0,t.x5,u,r]
  constructor
  · linarith only [mul_nonneg p.ha t.x1.le]
  · linarith only [mul_nonneg p.hn t.x1.le]

theorem aligned34 (s : F34 p y) (t : F35 p z) : g3 p y = g3 p z := by
  have a := s.r1
  have b := t.r1
  have c := s.r5
  have d := t.r5
  simp only [g1,g5,s.x2,s.x4,t.x2,t.x4] at a b c d
  have q : y 5 = z 5 := by
    have ne : 0 < 1 + p.n * p.d := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg p.hn p.hd)
    apply mul_left_cancel₀ ne.ne'
    linarith only [c,d,congrArg (fun u : ℝ => p.n*u) a,congrArg (fun u : ℝ => p.n*u) b]
  simp only [g3,s.x2,s.x3,s.x4,t.x2,t.x3,t.x4,q]

open Lean Elab Command in
run_cmd do
  for decl in #[``on34, ``on2734, ``compare23, ``compare35, ``compare05, ``aligned, ``aligned34] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Nested
