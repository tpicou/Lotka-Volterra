import Maths.SixSpeciesClassification.Hybrid.PortfolioFirstData

/-! The absent coordinate 2 can be nonpositive after the change of variables. -/
namespace Maths.SixSpeciesClassification.Hybrid.PortfolioSigned
open Maths.Counterexample
open PortfolioFirst
open PortfolioFourResident
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

private theorem d_nonpos {t : Gains} (hn : Nonneg t) (v : Piece t)
    (h2 : v.x 2 ≤ 0) (z4 : v.z 4 = 0) (z5 : v.z 5 = 0) : v.x 5 ≤ 0 := by
  have r4 := v.eq.r4.symm.trans z4
  have r5 := v.eq.r5.symm.trans z5
  by_contra! bad
  have h4 : v.x 4 ≤ 0 := by linarith only [r4,mul_nonneg hn.m bad.le]
  linarith only [r5,bad,mul_nonpos_of_nonneg_of_nonpos hn.n h2,
    mul_nonpos_of_nonneg_of_nonpos hn.p h4]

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
    (hs : 0 < q 3) (nonpos : q 2 ≤ 0) :
    let D := s.f.w+s.g.w+s.h.w
    let J := s.f.x 0+s.g.x 0+s.h.x 0
    let U := s.f.x 5+s.g.x 5+s.h.x 5
    (t.a*q 0 < t.b*q 1 → U ≤ 0) ∧
    (1+t.n*t.k+t.m*(t.p+t.n*t.j))*U ≤ t.n*(t.a*J-(t.b*q 1+t.i*q 3)*D) := by
  dsimp only
  obtain ⟨_,f1,f2,f3,f4,f5⟩ := s.pf
  obtain ⟨_,g1,g2,g3,g4,g5⟩ := s.pg
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := s.ph
  have m2 : s.f.z 2 + s.g.z 2 ≤ 0 := by
    have r := s.mean 2
    rw [s.pa.2.2.1,s.pb.2.2.1,s.pc.2.2.1,s.pd.2.2.1,s.pe.2.2.1,h2] at r
    linarith only [r]
  have eh := d_row (q := q) s.h h1 h3 h4 h5
  rw [h2] at eh
  constructor
  · intro less
    have hf := d_nonpos hn s.f (by rw [f2]; exact mul_nonpos_of_nonneg_of_nonpos s.f.nn nonpos) f4 f5
    have hg := d_nonpos hn s.g (by rw [g2]; exact mul_nonpos_of_nonneg_of_nonpos s.g.nn nonpos) g4 g5
    apply add_nonpos (add_nonpos hf hg)
    apply nonpos_of_mul_nonpos_right _ (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (one_pos : (0:ℝ) < 1) (mul_nonneg hn.n hn.k))
      (mul_nonneg hn.m (add_nonneg hn.p (mul_nonneg hn.n hn.j))))
    rw [eh,h0,mul_zero,add_zero]
    apply mul_nonpos_of_nonneg_of_nonpos hn.n
    linarith only [mul_le_mul_of_nonneg_right less.le s.h.nn,
      mul_nonneg (mul_nonneg hn.i hs.le) s.h.nn]
  · have ef := d_row (q := q) s.f f1 f3 f4 f5
    have eg := d_row (q := q) s.g g1 g3 g4 g5
    linarith only [ef,eg,eh,mul_nonpos_of_nonneg_of_nonpos hn.n m2]

open Lean Elab Command in
run_cmd do
  for decl in #[``d_estimates] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.PortfolioSigned
