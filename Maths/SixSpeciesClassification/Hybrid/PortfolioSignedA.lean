import Maths.SixSpeciesClassification.Hybrid.PortfolioFirstData
import Mathlib.Tactic.LinearCombination

/-! Weighted estimates for the faces 6, 22 and 38. In particular, a negative
total in coordinate 5 forces both faces with species 5 absent to have zero
mass. No division by a possibly vanishing coefficient is used. -/
namespace Maths.SixSpeciesClassification.Hybrid.PortfolioSigned

open Maths.Counterexample
open PortfolioFirst
open PortfolioFourResident

set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

private theorem eliminate_a {t : Gains} {q : State} (p : Piece t)
    (x0 : p.x 0 = p.w*q 0) (z1 : p.z 1 = 0) (z2 : p.z 2 = 0)
    (x3 : p.x 3 = p.w*q 3) :
    (1+t.n*t.k+t.b*(t.f+t.n*t.h))*p.x 5 =
      (t.n*t.a*q 0 - t.n*(t.i+t.b*t.g)*q 3)*p.w
      + (t.p+t.n*t.j+t.b*t.f*t.p)*p.x 4 + (1+t.b*t.f)*p.z 5 := by
  have h1 := p.eq.r1.symm.trans z1
  have h2 := p.eq.r2.symm.trans z2
  rw [x3] at h1
  rw [x0, x3] at h2
  linear_combination t.n*h2 - t.n*t.b*h1 - (1+t.b*t.f)*p.eq.r5

/-- The first two faces have total mass u and sums d and e in coordinates
5 and 4. The last has mass v and sums x and v*q in those coordinates. -/
private theorem scalar_a {u v d e x f g q r X Y m R : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hq : 0 < q) (hr : 0 < r)
    (hm : 0 ≤ m) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hx : 0 < X) (hy : 0 ≤ Y) (hr0 : 0 ≤ R) (hr1 : R ≤ X+m*Y)
    (hd : d = u*r) (he : e ≤ u*q) (hle : 0 ≤ e+m*d)
    (ab : X*d ≤ (f-g)*u+Y*e) (c : X*x = (f-g)*v+Y*(v*q)) :
    X*(d+x) ≤ (f-g)*(u+v)+Y*(e+v*q) ∧
    (e+v*q < 0 → 0 < d+x ∧ 0 ≤ e+v*q+m*(d+x)) ∧
    (d+x < 0 → -X*(d+x) ≤ g*(u+v)) ∧
    -R*(e+v*q) ≤ m*f*(u+v) := by
  have est : X*(d+x) ≤ (f-g)*(u+v)+Y*(e+v*q) := by
    linear_combination ab + c
  have cx (p : 0 < u) : 0 ≤ x := by
    have small : X*r ≤ f-g+Y*q := by
      apply le_of_mul_le_mul_left _ p
      rw [hd] at ab
      linear_combination ab + mul_le_mul_of_nonneg_left he hy
    have coef := (mul_pos hx hr).le.trans small
    by_contra! bad
    have h : 0 ≤ X*x := by
      linear_combination -c + mul_nonneg coef hv
    exact (mul_neg_of_pos_of_neg hx bad).not_ge h
  have pos (p : 0 < u) : 0 < d+x := by
    rw [hd]
    exact add_pos_of_pos_of_nonneg (mul_pos p hr) (cx p)
  have low (neg : e+v*q < 0) : 0 < d+x ∧ 0 ≤ e+v*q+m*(d+x) := by
    have p : 0 < u := by
      rcases hu.eq_or_lt with h|h
      · rw [← h, zero_mul] at hd
        rw [hd, mul_zero, add_zero] at hle
        exact (neg.not_ge (add_nonneg hle (mul_nonneg hv hq.le))).elim
      · exact h
    refine ⟨pos p, ?_⟩
    linear_combination hle + mul_nonneg hv hq.le + mul_nonneg hm (cx p)
  refine ⟨est,low,?_,?_⟩
  · intro bad
    have z := le_antisymm (not_lt.mp fun p => bad.not_ge (pos p).le) hu
    rw [z, zero_mul] at hd
    rw [hd, zero_add, z, zero_add]
    linear_combination -c + mul_nonneg hf hv + mul_nonneg hy (mul_nonneg hv hq.le)
  · rcases le_or_gt 0 (e+v*q) with h|h
    · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr0) h).trans
        (mul_nonneg (mul_nonneg hm hf) (add_nonneg hu hv))
    · have vb := (low h).2
      linear_combination mul_le_mul_of_nonneg_left est hm + mul_nonneg hx.le vb +
        mul_nonneg (mul_nonneg hm hg) (add_nonneg hu hv) +
        mul_nonneg (sub_nonneg.mpr hr1) (neg_nonneg.mpr h.le)

theorem a_estimates {t : Gains} {q : State} (s : System t q) (hn : Nonneg t)
    (hq : ∀ i : Species, i ≠ 2 → 0 < q i) :
    let A := s.a.w+s.b.w+s.c.w
    let ua := s.a.x 5+s.b.x 5+s.c.x 5
    let va := s.a.x 4+s.b.x 4+s.c.x 4
    let X := 1+t.n*t.k+t.b*(t.f+t.n*t.h)
    let Y := t.p+t.n*t.j+t.b*t.f*t.p
    X*ua ≤ t.n*(t.a*q 0-(t.i+t.b*t.g)*q 3)*A + Y*va ∧
    (va < 0 → 0 < ua ∧ 0 ≤ va + t.m*ua) ∧
    (ua < 0 → -X*ua ≤ t.n*(t.i+t.b*t.g)*A*q 3) ∧
    -(1+t.n*t.k+t.m*(t.p+t.n*t.j))*va ≤ t.n*t.m*t.a*A*q 0 := by
  obtain ⟨a0,a1,a2,a3,a4,a5⟩ := s.pa
  obtain ⟨b0,b1,b2,b3,b4,b5⟩ := s.pb
  obtain ⟨c0,c1,c2,c3,c4,c5⟩ := s.pc
  have ha := eliminate_a (q := q) s.a a0 a1 a2 a3
  have hb := eliminate_a (q := q) s.b b0 b1 b2 b3
  have hc := eliminate_a (q := q) s.c c0 c1 c2 c3
  rw [c4, c5, mul_zero, add_zero] at hc
  have hx := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hn.n hn.k))
    (mul_nonneg hn.b (add_nonneg hn.f (mul_nonneg hn.n hn.h)))
  have hy := add_nonneg (add_nonneg hn.p (mul_nonneg hn.n hn.j))
    (mul_nonneg (mul_nonneg hn.b hn.f) hn.p)
  have hr := add_nonneg (add_nonneg zero_le_one (mul_nonneg hn.n hn.k))
    (mul_nonneg hn.m (add_nonneg hn.p (mul_nonneg hn.n hn.j)))
  have hd : s.a.x 5+s.b.x 5 = (s.a.w+s.b.w)*q 5 := by rw [a5,b5,add_mul]
  have he : s.a.x 4+s.b.x 4 ≤ (s.a.w+s.b.w)*q 4 := by
    have h4 := s.b.eq.r4.symm.trans b4
    rw [b5] at h4
    rw [a4]
    linear_combination h4 + mul_nonneg hn.m (mul_nonneg s.b.nn (hq 5 (by decide)).le) +
      mul_nonneg s.b.nn (hq 4 (by decide)).le
  have hle : 0 ≤ s.a.x 4+s.b.x 4+t.m*(s.a.x 5+s.b.x 5) := by
    rw [a4,a5]
    linear_combination -(s.b.eq.r4.symm.trans b4) + mul_nonneg s.a.nn (hq 4 (by decide)).le +
      mul_nonneg hn.m (mul_nonneg s.a.nn (hq 5 (by decide)).le)
  have hr1 : 1+t.n*t.k+t.m*(t.p+t.n*t.j) ≤
      1+t.n*t.k+t.b*(t.f+t.n*t.h)+t.m*(t.p+t.n*t.j+t.b*t.f*t.p) := by
    linear_combination mul_nonneg hn.b (add_nonneg hn.f (mul_nonneg hn.n hn.h)) +
      mul_nonneg hn.m (mul_nonneg (mul_nonneg hn.b hn.f) hn.p)
  have hab : (1+t.n*t.k+t.b*(t.f+t.n*t.h))*(s.a.x 5+s.b.x 5) ≤
      (t.n*t.a*q 0-t.n*(t.i+t.b*t.g)*q 3)*(s.a.w+s.b.w) +
      (t.p+t.n*t.j+t.b*t.f*t.p)*(s.a.x 4+s.b.x 4) := by
    linear_combination ha + hb + mul_le_mul_of_nonneg_left s.mean5
      (add_nonneg zero_le_one (mul_nonneg hn.b hn.f))
  have z := scalar_a (add_nonneg s.a.nn s.b.nn) s.c.nn (hq 4 (by decide)) (hq 5 (by decide)) hn.m
    (mul_nonneg (mul_nonneg hn.n hn.a) (hq 0 (by decide)).le)
    (mul_nonneg (mul_nonneg hn.n (add_nonneg hn.i (mul_nonneg hn.b hn.g))) (hq 3 (by decide)).le)
    hx hy hr hr1 hd he hle hab hc
  dsimp only
  rw [c4]
  refine ⟨?_,z.2.1,?_,?_⟩
  · linear_combination z.1
  · intro bad
    linear_combination z.2.2.1 bad
  · linear_combination z.2.2.2

open Lean Elab Command in
run_cmd do
  for decl in #[``a_estimates] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.PortfolioSigned
