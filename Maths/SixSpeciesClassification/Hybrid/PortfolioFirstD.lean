import Maths.SixSpeciesClassification.Hybrid.PortfolioFirstData

/-! Point 2028, block D of the common proof for groups 1 through 4.
The only possible negative contribution to the sum in coordinate 0
of this block is on face 49. The mean in row 2 controls it using 48. -/
namespace Maths.SixSpeciesClassification.Hybrid.PortfolioFirst
open Maths.Counterexample
open PortfolioFourResident
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

private theorem d_signs {t : Gains} (hn : Nonneg t) (v : Piece t)
    (h2 : 0 ≤ v.x 2) (z4 : v.z 4 = 0) (z5 : v.z 5 = 0) :
    v.x 4 ≤ 0 ∧ 0 ≤ v.x 5 := by
  have r4 := v.eq.r4.symm.trans z4
  have r5 := v.eq.r5.symm.trans z5
  have h5 : 0 ≤ v.x 5 := by
    by_contra! bad
    have h4 : 0 ≤ v.x 4 := by linarith only [r4,mul_nonpos_of_nonneg_of_nonpos hn.m bad.le]
    linarith only [r5,bad,mul_nonneg hn.n h2,mul_nonneg hn.p h4]
  exact ⟨by linarith only [r4,mul_nonneg hn.m h5],h5⟩

private theorem d_row {t : Gains} {q : State} (v : Piece t)
    (x1 : v.x 1 = v.w*q 1) (x3 : v.x 3 = v.w*q 3)
    (z4 : v.z 4 = 0) (z5 : v.z 5 = 0) :
    (1+t.n*t.k+t.m*(t.p+t.n*t.j))*v.x 5 =
      t.n*(t.a*v.x 0-(t.b*q 1+t.i*q 3)*v.w) + t.n*v.z 2 := by
  have r4 := v.eq.r4.symm.trans z4
  have r5 := v.eq.r5.symm.trans z5
  rw [v.eq.r2,x1,x3]
  linear_combination r5 + (t.p+t.n*t.j)*r4

theorem d_estimates {t : Gains} {q : State} (s : System t q) (hn : Nonneg t)
    (hq : ∀ i, 0 < q i) :
    let D := s.f.w+s.g.w+s.h.w
    let J := s.f.x 0+s.g.x 0+s.h.x 0
    let U := s.f.x 5+s.g.x 5+s.h.x 5
    0 ≤ J ∧ (0 < D → 0 < J) ∧ J ≤ D*q 0 ∧
    (1+t.n*t.k+t.m*(t.p+t.n*t.j))*U ≤ t.n*(t.a*J-(t.b*q 1+t.i*q 3)*D) := by
  dsimp only
  obtain ⟨f0,f1,f2,f3,f4,f5⟩ := s.pf
  obtain ⟨g0,g1,g2,g3,g4,g5⟩ := s.pg
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := s.ph
  have mf := mul_nonneg s.f.nn (hq 2).le
  have mg := mul_nonneg s.g.nn (hq 2).le
  obtain ⟨nf,pf⟩ := d_signs hn s.f (by rw [f2]; exact mf) f4 f5
  obtain ⟨ng,pg⟩ := d_signs hn s.g (by rw [g2]; exact mg) g4 g5
  have g_low : s.g.x 0 ≤ 0 := by
    have r := s.g.eq.r0.symm.trans g0
    rw [g3] at r
    linarith only [r,mul_nonneg hn.c (mul_nonneg s.g.nn (hq 3).le),
      mul_nonpos_of_nonneg_of_nonpos hn.d ng,mul_nonneg hn.e pg]
  have m2 : s.f.z 2 + s.g.z 2 ≤ 0 := by
    have r := s.mean 2
    rw [s.pa.2.2.1,s.pb.2.2.1,s.pc.2.2.1,s.pd.2.2.1,s.pe.2.2.1,h2] at r
    linarith only [r]
  have used (p : 0 < s.f.w+s.g.w) : 0 < s.f.x 0+s.g.x 0 := by
    by_contra! bad
    have r := m2
    rw [s.f.eq.r2,s.g.eq.r2,f1,f2,f3,g1,g2,g3] at r
    linarith only [r,mul_nonpos_of_nonneg_of_nonpos hn.a bad,mul_pos p (hq 2),
      mul_nonneg hn.b (mul_nonneg p.le (hq 1).le),
      mul_nonneg hn.i (mul_nonneg p.le (hq 3).le),
      mul_nonpos_of_nonneg_of_nonpos hn.j (add_nonpos nf ng),
      mul_nonneg hn.k (add_nonneg pf pg)]
  have weak : 0 ≤ s.f.x 0+s.g.x 0 := by
    rcases (add_nonneg s.f.nn s.g.nn).eq_or_lt with z|p
    · have fz : s.f.w = 0 := by linarith only [z,s.f.nn,s.g.nn]
      have gz : s.g.w = 0 := by linarith only [z,s.f.nn,s.g.nn]
      rw [s.f.zero fz,s.g.zero gz,zero_add]
    · exact (used p).le
  have ph : 0 ≤ s.h.x 0 := by rw [h0]; exact mul_nonneg s.h.nn (hq 0).le
  refine ⟨add_nonneg weak ph,?_,?_,?_⟩
  · intro p
    rcases s.h.nn.eq_or_lt with z|pos
    · exact add_pos_of_pos_of_nonneg (used (by linarith only [z,p])) ph
    · rw [h0]
      exact add_pos_of_nonneg_of_pos weak (mul_pos pos (hq 0))
  · rw [f0,h0]
    linarith only [g_low,mul_nonneg s.g.nn (hq 0).le]
  · have ef := d_row (q := q) s.f f1 f3 f4 f5
    have eg := d_row (q := q) s.g g1 g3 g4 g5
    have eh := d_row (q := q) s.h h1 h3 h4 h5
    rw [h2] at eh
    linarith only [ef,eg,eh,mul_nonpos_of_nonneg_of_nonpos hn.n m2]

open Lean Elab Command in
run_cmd do
  for decl in #[``d_estimates] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.PortfolioFirst
