import Maths.SixSpeciesClassification.Hybrid.PortfolioFirst
import Maths.SixSpeciesClassification.Hybrid.PortfolioSignedA
import Maths.SixSpeciesClassification.Hybrid.PortfolioSignedC
import Maths.SixSpeciesClassification.Hybrid.PortfolioSignedD
import Maths.SixSpeciesClassification.Hybrid.PortfolioSignedFinish

/-! The eight-face exclusion with either sign at coordinate 2.
Each piece stores mass times residual and mass times normalized rate. -/
namespace Maths.SixSpeciesClassification.Hybrid.PortfolioSigned
open Maths.Counterexample
open PortfolioFirst
open PortfolioFourResident
set_option maxHeartbeats 28000000
set_option maxRecDepth 16000

private theorem remove5 {t : Gains} (r : Piece t) (h : r.z 5 = 0) :
    t.n*r.z 1 = t.n*(r.x 1 - t.g*r.x 3) - (t.f+t.n*t.h)*r.x 5 + t.f*t.p*r.x 4 := by
  rw [r.eq.r1]
  rw [r.eq.r5] at h
  linear_combination t.f*h

private theorem remove25 {t : Gains} (r : Piece t) (h2 : r.z 2 = 0) (h5 : r.z 5 = 0) :
    (1+t.n*t.k)*r.x 5 =
    t.n*(t.a*r.x 0-t.b*r.x 1-t.i*r.x 3)+(t.p+t.n*t.j)*r.x 4 := by
  rw [r.eq.r2] at h2
  rw [r.eq.r5] at h5
  linear_combination t.n*h2 + h5

private theorem three_zero {t : Gains} {a b c : Piece t} (hw : a.w+b.w+c.w = 0)
    (i : Species) : a.x i + b.x i + c.x i = 0 := by
  rw [a.zero (by linarith only [hw,a.nn,b.nn,c.nn]),
    b.zero (by linarith only [hw,a.nn,b.nn,c.nn]), c.zero (by linarith only [hw,a.nn,b.nn,c.nn]),
    add_zero,add_zero]

theorem excludes {t : Gains} {q : State} (s : System t q)
    (hn : Nonneg t) (hq : ∀ i : Species, i ≠ 2 → 0 < q i) : False := by
  by_cases pos : 0 < q 2
  · apply PortfolioFirst.excludes s hn
    intro i
    by_cases eq : i = 2
    · rw [eq]; exact pos
    · exact hq i eq
  have nonpos := le_of_not_gt pos
  have ae := PortfolioSigned.a_estimates s hn hq
  have de := PortfolioSigned.d_estimates s hn (hq 3 (by decide)) nonpos
  obtain ⟨a,b,c,d,e,f,g,h,pa,pb,pc,pd,pe,pf,pg,ph,mass,mean⟩ := s
  dsimp only at ae de
  obtain ⟨aa,av,au,ar⟩ := ae
  obtain ⟨boundD,dd⟩ := de
  obtain ⟨a0,a1,_,a3,_,_⟩ := pa
  obtain ⟨b0,b1,_,b3,_,_⟩ := pb
  obtain ⟨c0,c1,_,c3,_,_⟩ := pc
  obtain ⟨d0,d1,d2,d3,d4,d5⟩ := pd
  obtain ⟨e0,e1,e2,e3,e4,e5⟩ := pe
  obtain ⟨_,f1,_,f3,f4,f5⟩ := pf
  obtain ⟨_,g1,_,g3,g4,g5⟩ := pg
  obtain ⟨_,h1,_,h3,h4,h5⟩ := ph
  have A := add_nonneg (add_nonneg a.nn b.nn) c.nn
  have D := add_nonneg (add_nonneg f.nn g.nn) h.nn
  have sm : a.w+b.w+c.w+d.w+e.w+(f.w+g.w+h.w) = 1 := by linarith only [mass]
  have H := add_pos_of_pos_of_nonneg (one_pos : (0:ℝ) < 1) (mul_nonneg hn.n hn.k)
  have F := add_nonneg hn.f (mul_nonneg hn.n hn.h)
  have Z := add_nonneg hn.p (mul_nonneg hn.n hn.j)
  have Y := add_nonneg Z (mul_nonneg (mul_nonneg hn.b hn.f) hn.p)
  have d0' : d.x 0 = -t.c*(d.w*q 3)+t.d*(d.w*q 4)-t.e*d.x 5 := by
    rw [d.eq.r0,d3,d4] at d0
    linarith only [d0]
  have e3' : e.x 3 = t.l*e.x 5 := by
    rw [e.eq.r3] at e3
    exact sub_eq_zero.mp e3
  have f4' : f.x 4 = -t.m*f.x 5 := by rw [f.eq.r4] at f4; linarith only [f4]
  have g4' : g.x 4 = -t.m*g.x 5 := by rw [g.eq.r4] at g4; linarith only [g4]
  have h4' : h.x 4 = -t.m*h.x 5 := by rw [h.eq.r4] at h4; linarith only [h4]
  have cc : (1+t.n*t.k+t.n*t.i*t.l)*e.x 5 =
      (t.n*(t.a*q 0-t.b*q 1)+(t.p+t.n*t.j)*q 4)*e.w := by
    have hh := remove25 e e2 e5
    rw [e0,e1,e3',e4] at hh
    linarith only [hh]
  have bb : (1+t.n*t.k+t.n*t.a*t.e)*d.x 5 ≤
      (t.n*t.a*t.d*q 4+(t.p+t.n*t.j)*q 4)*d.w := by
    have hh := remove25 d d2 d5
    rw [d0',d1,d3,d4] at hh
    linarith only [hh, mul_nonneg (mul_nonneg hn.n hn.b) (mul_nonneg d.nn (hq 1 (by decide)).le),
      mul_nonneg (mul_nonneg hn.n (add_nonneg (mul_nonneg hn.a hn.c) hn.i))
        (mul_nonneg d.nn (hq 3 (by decide)).le)]
  have r3 := mean 3
  rw [a.eq.r3,b.eq.r3,c.eq.r3,d.eq.r3,e.eq.r3,f.eq.r3,g.eq.r3,h.eq.r3,
    a3,b3,c3,d3,e3',f3,g3,h3] at r3
  have r4 := mean 4
  rw [a.eq.r4,b.eq.r4,c.eq.r4,d.eq.r4,e.eq.r4,f.eq.r4,g.eq.r4,h.eq.r4,
    d4,e4,f4',g4',h4'] at r4
  have r1 := mul_nonpos_of_nonneg_of_nonpos hn.n (mean 1)
  rw [a1,b1,c1,zero_add,zero_add,zero_add,mul_add,mul_add,mul_add,mul_add,
    remove5 d d5,remove5 e e5,remove5 f f5,remove5 g g5,remove5 h h5,
    d1,d3,d4,e1,e3',e4,f1,f3,f4',g1,g3,g4',h1,h3,h4'] at r1
  have uc := PortfolioSigned.c_nonneg (ub := d.x 5) hn.a hn.b hn.i hn.g hn.l hn.m hn.n (mul_nonneg hn.f hn.p)
    H F Z rfl Y (hq 0 (by decide)) (hq 1 (by decide)) (hq 3 (by decide)) (hq 4 (by decide)) A d.nn e.nn D sm
    boundD aa av au cc
    (by linarith only [r1,congrArg (fun u : ℝ => t.n*q 1*u) mass,
      congrArg (fun u : ℝ => t.n*t.g*q 3*u) mass])
    (by linarith only [r3,congrArg (fun u : ℝ => q 3*u) mass])
    (by linarith only [r4])
  have r0 := mean 0
  rw [d0,a.eq.r0,b.eq.r0,c.eq.r0,e.eq.r0,f.eq.r0,g.eq.r0,h.eq.r0,
    a0,b0,c0,e0,a3,b3,c3,e3',e4,f3,g3,h3,f4',g4',h4'] at r0
  refine PortfolioSigned.finish (ua := a.x 5+b.x 5+c.x 5) (jd := f.x 0+g.x 0+h.x 0)
    hn.a hn.d hn.e hn.l hn.m hn.n H Z (hq 0 (by decide)) (hq 3 (by decide)) (hq 4 (by decide))
    A d.nn e.nn D sm ?_ (fun w => d.zero w 5) (fun w => three_zero w 5) (fun w => e.zero w 5) ?_ ar bb uc ?_ ?_ ?_ ?_
  · exact fun w => ⟨three_zero w 5,three_zero w 4⟩
  · intro ua va
    linarith only [aa,mul_nonneg (mul_nonneg hn.b F) ua,
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hn.b hn.f) hn.p) va,
      mul_nonneg (mul_nonneg hn.n (add_nonneg hn.i (mul_nonneg hn.b hn.g)))
        (mul_nonneg (hq 3 (by decide)).le A)]
  · linarith only [dd,mul_nonneg hn.n (mul_nonneg (add_nonneg (mul_nonneg hn.b (hq 1 (by decide)).le)
      (mul_nonneg hn.i (hq 3 (by decide)).le)) D)]
  · linarith only [r0,mul_nonneg hn.c (mul_nonneg (add_nonneg A D) (hq 3 (by decide)).le),
      mul_nonneg (mul_nonneg hn.c hn.l) uc]
  · linarith only [r3,congrArg (fun u : ℝ => q 3*u) mass]
  · linarith only [r4]

open Lean Elab Command in
run_cmd do
  for decl in #[``excludes] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.PortfolioSigned
