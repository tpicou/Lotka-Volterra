import Maths.SixSpeciesClassification.Hybrid.NestedTable

namespace Maths.SixSpeciesClassification.Hybrid.Nested
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000
set_option Elab.async false

variable {p : Params} {w : ℕ → ℝ} {x : ℕ → Pop} {y z : Pop}

theorem sixty_cap (o : Normal p) (s : F60 p z) : z 5 ≤ 1 := by
  have r := s.r2
  have t := s.r3
  have q := s.r4
  have k := s.r5
  simp only [g2,g3,g4,g5,s.x0,s.x1] at r t q k
  have y2 : z 2 - 1 = p.e * (z 3 - 1) := by linarith only [r,o.r2]
  have y3 : (1+p.f*p.e)*(z 3 - 1) = p.g*(z 4 - 1) + p.h*(z 5 - 1) := by
    linarith only [t,o.r3,congrArg (fun w : ℝ => p.f*w) y2]
  have hp : 0 < 1+p.f*p.e := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg p.hf p.he)
  by_contra! above
  have gt : 0 < z 4 - 1 := by
    by_contra! low
    have v : p.v * (z 2 - 1) ≤ 0 := by
      rcases o.hv with h|h
      · rw [h] at y3
        have d : z 3 - 1 ≤ 0 := by
          apply nonpos_of_mul_nonpos_right _ hp
          linarith only [y3,mul_nonpos_of_nonneg_of_nonpos p.hg low]
        rw [y2]
        exact mul_nonpos_of_nonneg_of_nonpos p.hv (mul_nonpos_of_nonneg_of_nonpos p.he d)
      · rw [h,zero_mul]
    linarith only [k,o.r5,p.hn,v,mul_nonpos_of_nonneg_of_nonpos p.hp low,above]
  have h3 : 0 ≤ z 3 - 1 := by
    apply nonneg_of_mul_nonneg_right _ hp
    rw [y3]
    exact add_nonneg (mul_nonneg p.hg gt.le) (mul_nonneg p.hh (sub_nonneg.mpr above.le))
  have h2 : 0 ≤ z 2 - 1 := y2.symm ▸ mul_nonneg p.he h3
  linarith only [q,o.r4,p.hj,mul_nonneg p.hk h2,mul_nonneg p.hl h3,
    mul_nonneg p.hm (sub_nonneg.mpr above.le),gt]

theorem compare60 (o : Normal p) (r : F49 p y) (t : F60 p z) :
    z 4 ≤ y 4 ∧ 0 < g3 p y := by
  have a := r.r5
  have b := t.r5
  have c := r.r4
  have d := t.r4
  have e := t.r3
  simp only [g3,g4,g5,r.x1,r.x2,r.x3,t.x0,t.x1] at a b c d e ⊢
  have m : z 4 ≤ y 4 := by
    by_contra! high
    have hi : y 5 ≤ z 5 := by
      linarith only [a,b,mul_nonneg p.hv t.x2.le,mul_le_mul_of_nonneg_left high.le p.hp]
    linarith only [c,d,high,mul_nonneg p.hj r.x0.le,mul_nonneg p.hk t.x2.le,
      mul_nonneg p.hl t.x3.le,mul_le_mul_of_nonneg_left hi p.hm]
  refine ⟨m,?_⟩
  have q : p.h * z 5 ≤ p.h * y 5 := by
    rcases o.hv with h|h
    · rw [h,zero_mul,zero_mul]
    · rw [h] at a b
      apply mul_le_mul_of_nonneg_left _ p.hh
      linarith only [a,b,mul_le_mul_of_nonneg_left m p.hp]
  linarith only [e,t.x3,mul_nonneg p.hf t.x2.le,mul_le_mul_of_nonneg_left m p.hg,q]

theorem compare0 (o : Normal p) (r : F49 p y) (t : F60 p z)
    (sw : p.v = 0 ∨ (p.u = 0 ∧ g1 p y ≤ 0)) : 0 < g0 p z := by
  have h := (compare60 o r t).1
  have m : z 5 ≤ y 5 := by
    rcases sw with hv|⟨hu,bad⟩
    · have a := r.r5
      have b := t.r5
      simp only [g5,r.x1,t.x1,hv] at a b
      linarith only [a,b,mul_le_mul_of_nonneg_left h p.hp]
    · simp only [g1,r.x1,hu] at bad
      have f := o.r1
      rw [hu] at f
      have hi : 1 < y 5 := by
        by_contra! low
        linarith only [bad,f,mul_nonneg p.hd (sub_nonneg.mpr low)]
      exact le_trans (sixty_cap o t) hi.le
  have c := r.r0
  simp only [g0,r.x1,t.x0,t.x1] at c ⊢
  linarith only [c,r.x0,mul_le_mul_of_nonneg_left h p.hb,mul_le_mul_of_nonneg_left m p.hc]

theorem fifty_zero (o : Normal p) (s : F50 p z) (bad : g3 p z ≤ 0) : 0 < g0 p z := by
  have a := s.r1
  have b := s.r5
  simp only [g1,g5,g3,s.x2,s.x3] at a b bad
  have d : (1+p.n*p.d)*(1-z 5) = p.v + (p.n*p.u+p.p)*(1-z 4) := by
    linarith only [b,o.r5,congrArg (fun t : ℝ => p.n*t) a,congrArg (fun t : ℝ => p.n*t) o.r1]
  have hn : 0 < 1 + p.n*p.d := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg p.hn p.hd)
  have coeff := add_nonneg (mul_nonneg p.hn p.hu) p.hp
  have hi : 0 ≤ 1 - z 4 := by
    by_contra! high
    have hc : p.h*(1-z 5) ≤ 0 := by
      rcases o.hv with h|h
      · rw [h,zero_mul]
      · rw [h,zero_add] at d
        exact mul_nonpos_of_nonneg_of_nonpos p.hh (nonpos_of_mul_nonpos_right
          (le_trans d.le (mul_nonpos_of_nonneg_of_nonpos coeff high.le)) hn)
    linarith only [bad,o.r3,p.hf,hc,mul_nonpos_of_nonneg_of_nonpos p.hg high.le]
  have lo := nonneg_of_mul_nonneg_right (le_trans (add_nonneg p.hv (mul_nonneg coeff hi)) d.ge) hn
  have h1 : 0 ≤ p.a * (z 1 - 1) := by
    rcases o.au with k|k
    · rw [k,zero_mul]
    · have f := o.r1
      rw [k] at a f
      apply mul_nonneg p.ha
      linarith only [a,f,mul_nonneg p.hd lo]
  simp only [g0,s.x0]
  linarith only [o.r0,h1,mul_nonneg p.hb hi,mul_nonneg p.hc lo]

theorem one_above (hy : y 1 = 0) (hy2 : 0 ≤ y 2) (hy3 : 0 < y 3) (hy5 : y 5 = 0)
    (hr : g3 p y = 0) (t : F50 p z) (bad : g3 p z ≤ 0) : 0 < g1 p y := by
  have a := t.r1
  simp only [g3,g1,hy,hy5,t.x2,t.x3] at a hr bad ⊢
  have h : 0 < p.g * (y 4 - z 4) := by
    linarith only [hr,bad,hy3,mul_nonneg p.hf hy2,mul_nonneg p.hh t.x5.le]
  linarith only [a,t.x1,mul_nonneg p.hd t.x5.le,
    mul_nonneg p.hu (pos_of_mul_pos_right h p.hg).le]

theorem resident_above (hy5 : y 5 = 0) (a : g1 p y = 0) (t : F50 p z) : z 4 < y 4 → z 1 ≤ y 1 := by
  intro h
  have b := t.r1
  simp only [g1,hy5] at a b
  linarith only [a,b,mul_nonneg p.hd t.x5.le,mul_le_mul_of_nonneg_left h.le p.hu]

open Lean Elab Command in
run_cmd do
  for decl in #[``sixty_cap, ``compare60, ``compare0, ``fifty_zero, ``one_above, ``resident_above] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Nested
