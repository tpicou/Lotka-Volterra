import Maths.SixSpeciesClassification.Hybrid.Joint60Support

/-! The final four groups of the nested occupation problem. The masses
are arbitrary and may include conditional averages in groups B and D.
No rate normalization, switch constraints or principal-minor assumptions
are needed after the reduction. Coordinates are numbered from zero. -/
namespace Maths.SixSpeciesClassification.Hybrid.Nested
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option Elab.async false

abbrev Pop := Fin 6 → ℝ

structure Params where
  r : Pop
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  h : ℝ
  g : ℝ
  j : ℝ
  k : ℝ
  l : ℝ
  m : ℝ
  n : ℝ
  p : ℝ
  u : ℝ
  v : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  hd : 0 ≤ d
  he : 0 ≤ e
  hf : 0 ≤ f
  hh : 0 ≤ h
  hg : 0 ≤ g
  hj : 0 ≤ j
  hk : 0 ≤ k
  hl : 0 ≤ l
  hm : 0 ≤ m
  hn : 0 ≤ n
  hp : 0 ≤ p
  hu : 0 ≤ u
  hv : 0 ≤ v

def g0 (p : Params) (z : Pop) := p.r 0 - z 0 + p.a * z 1 - p.b * z 4 - p.c * z 5
def g1 (p : Params) (z : Pop) := p.r 1 - z 1 + p.u * z 4 - p.d * z 5
def g2 (p : Params) (z : Pop) := p.r 2 - z 2 + p.e * z 3
def g3 (p : Params) (z : Pop) := p.r 3 - z 3 - p.f * z 2 + p.g * z 4 + p.h * z 5
def g4 (p : Params) (z : Pop) := p.r 4 - z 4 + p.j * z 0 - p.k * z 2 - p.l * z 3 - p.m * z 5
def g5 (p : Params) (z : Pop) := p.r 5 - z 5 + p.n * z 1 + p.v * z 2 + p.p * z 4

/-- A is 25, B averages 28 and 30, C is 49, D averages 34, 35 and 50.
Optional coordinates have only a nonnegativity assumption. -/
structure Core (p : Params) (a b c d : Pop) : Prop where
  a0 : 0 < a 0
  a1 : a 1 = 0
  a2 : a 2 = 0
  a3 : 0 < a 3
  a4 : 0 < a 4
  a5 : a 5 = 0
  aR0 : g0 p a = 0
  aR3 : g3 p a = 0
  aR4 : g4 p a = 0
  b0 : b 0 = 0
  b1 : 0 ≤ b 1
  b2 : 0 < b 2
  b3 : 0 < b 3
  b4 : 0 < b 4
  b5 : b 5 = 0
  bR2 : g2 p b = 0
  bR3 : g3 p b = 0
  bR4 : g4 p b = 0
  c0 : 0 < c 0
  c1 : c 1 = 0
  c2 : c 2 = 0
  c3 : c 3 = 0
  c4 : 0 < c 4
  c5 : 0 < c 5
  cR0 : g0 p c = 0
  cR4 : g4 p c = 0
  cR5 : g5 p c = 0
  d0 : 0 ≤ d 0
  d1 : 0 < d 1
  d2 : d 2 = 0
  d3 : d 3 = 0
  d4 : 0 ≤ d 4
  d5 : 0 < d 5
  dR1 : g1 p d = 0
  dR5 : g5 p d = 0
  dR4 : g4 p d ≤ 0

/-- Necessary inequalities from the six nonpositive means. The constraint
on coordinate 4 is in Core. Nonnegative contributions have been dropped. -/
structure Mass (p : Params) (a b c d : Pop) (wa wb wc wd : ℝ) : Prop where
  pa : 0 < wa
  pb : 0 < wb
  pc : 0 < wc
  pd : 0 < wd
  m0 : wd * g0 p d ≤ wb * (-g0 p b)
  m1 : wa * g1 p a ≤ wc * (-g1 p c)
  m2 : wa * g2 p a ≤ (wc + wd) * (-p.r 2)
  m3 : wc * g3 p c ≤ wd * (-g3 p d)
  m5 : wb * g5 p b ≤ wa * (-g5 p a)

variable {p : Params} {a b c d : Pop} {wa wb wc wd : ℝ}

/-- At least one of A,B must fail to gain at 5. Comparison with C
then forces C to gain at 3. -/
theorem gain_three (s : Core p a b c d) (w : Mass p a b c d wa wb wc wd) :
    0 < g3 p c := by
  have r := s.cR5
  simp only [g5, s.c1, s.c2, mul_zero, add_zero] at r
  by_cases ha : g5 p a ≤ 0
  · simp only [g5, s.a5, s.a1, s.a2, mul_zero, add_zero, sub_zero] at ha
    have ac : 0 < p.p * (c 4 - a 4) := by linarith only [ha, r, s.c5]
    have o := pos_of_mul_pos_right ac p.hp
    have t := s.aR3
    simp only [g3, s.a2, s.a5, s.c2, s.c3, mul_zero, sub_zero, add_zero] at t ⊢
    linarith only [t, s.a3, mul_nonneg p.hg o.le, mul_nonneg p.hh s.c5.le]
  · have hb := lt_of_le_of_lt w.m5 (mul_neg_of_pos_of_neg w.pa (neg_lt_zero.mpr (lt_of_not_ge ha)))
    have h := neg_of_mul_neg_right hb w.pb.le
    simp only [g5, s.b5, sub_zero] at h
    have bc : 0 < p.p * (c 4 - b 4) := by
      linarith only [h, r, s.c5, mul_nonneg p.hn s.b1, mul_nonneg p.hv s.b2.le]
    have o := pos_of_mul_pos_right bc p.hp
    have t := s.bR3
    simp only [g3, s.b5, s.c2, s.c3, mul_zero, add_zero, sub_zero] at t ⊢
    linarith only [t, s.b3, mul_nonneg p.hg o.le, mul_nonneg p.hh s.c5.le,
      mul_nonneg p.hf s.b2.le]

theorem weight_bound {wa wb wc wd a b c d p q g r0d r0b r5b r5a r3c r3d : ℝ}
    (ha : 0 < wa) (hb : 0 < wb) (hc : 0 < wc) (hd : 0 < wd)
    (hp : 0 < p) (hq : 0 < q) (hg : 0 < g) (ac : a < c)
    (m0 : wd * r0d ≤ wb * (-r0b)) (m5 : wb * r5b ≤ wa * (-r5a))
    (m3 : wc * r3c ≤ wd * (-r3d))
    (d0 : q * (c - d) < r0d) (b0 : -r0b < q * (b - c))
    (b5 : p * (b - c) < r5b) (a5 : -r5a < p * (c - a))
    (c3 : g * (c - a) < r3c) (d3 : -r3d < g * (a - d)) : wc + wd < wa := by
  have z0 : wd * (c - d) < wb * (b - c) := by
    apply lt_of_mul_lt_mul_left _ hq.le
    linarith only [mul_lt_mul_of_pos_left d0 hd, m0, mul_lt_mul_of_pos_left b0 hb]
  have z5 : wb * (b - c) < wa * (c - a) := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [mul_lt_mul_of_pos_left b5 hb, m5, mul_lt_mul_of_pos_left a5 ha]
  have z3 : wc * (c - a) < wd * (a - d) := by
    apply lt_of_mul_lt_mul_left _ hg.le
    linarith only [mul_lt_mul_of_pos_left c3 hc, m3, mul_lt_mul_of_pos_left d3 hd]
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr ac.le)
  linarith only [z0, z5, z3]

theorem double_gap {wa wc d c k r s : ℝ}
    (hw : wc < wa) (hc : 0 < wc) (hd : 0 < d) (hk : 0 < k)
    (m : wa * r ≤ wc * (-s)) (ra : k * d < r) (sc : -s < k * (c - d)) :
    d < c - d := by
  apply lt_of_mul_lt_mul_left _ hk.le
  apply lt_of_mul_lt_mul_left _ hc.le
  exact lt_trans (mul_lt_mul_of_pos_right hw (mul_pos hk hd))
    (lt_trans (mul_lt_mul_of_pos_left ra (lt_trans hc hw))
      (lt_of_le_of_lt m (mul_lt_mul_of_pos_left sc hc)))

theorem finish {p : Params} {a b c d : Pop} {wa wb wc wd : ℝ}
    (s : Core p a b c d) (w : Mass p a b c d wa wb wc wd)
    (mw : wc + wd < wa) (ba : a 4 < b 4) (ad : d 4 < a 4)
    (cd : d 4 < c 4) (ac : a 4 < c 4) (gap : d 5 < c 5 - d 5) : False := by
  have ar := s.aR4
  have br := s.bR4
  have cr := s.cR4
  have dr := s.dR4
  simp only [g4, s.a2, s.a5] at ar
  simp only [g4, s.b0, s.b5] at br
  simp only [g4, s.c2, s.c3] at cr
  simp only [g4, s.d2, s.d3] at dr
  have jd := mul_nonneg p.hj s.d0
  have kb := mul_nonneg p.hk s.b2.le
  have cj : p.m * (c 5 - d 5) < p.j * c 0 := by
    linarith only [cr, dr, cd, jd]
  have bl : p.l * b 3 < p.m * d 5 := by
    linarith only [br, dr, ba, ad, jd, kb]
  have ca : c 0 ≤ a 0 := by
    have az := s.aR0
    have cz := s.cR0
    simp only [g0, s.a1, s.a5] at az
    simp only [g0, s.c1] at cz
    linarith only [az, cz, mul_le_mul_of_nonneg_left ac.le p.hb,
      mul_nonneg p.hc s.c5.le]
  have ab : p.j * c 0 < p.l * (a 3 - b 3) := by
    linarith only [ar, br, ba, kb, mul_le_mul_of_nonneg_left ca p.hj]
  have strict : p.l * b 3 < p.l * (a 3 - b 3) := by
    linarith only [bl, mul_le_mul_of_nonneg_left gap.le p.hm, cj, ab]
  have above : b 3 < a 3 - b 3 := by
    by_contra h
    exact (not_le_of_gt strict) (mul_le_mul_of_nonneg_left (le_of_not_gt h) p.hl)
  have bq := s.bR2
  simp only [g2] at bq
  have positive : 0 < g2 p a := by
    simp only [g2, s.a2]
    linarith only [bq, s.b2, mul_nonneg p.he (lt_trans s.b3 above).le]
  have beats : -p.r 2 < g2 p a := by
    simp only [g2, s.a2]
    linarith only [bq, s.b2, mul_le_mul_of_nonneg_left above.le p.he]
  exact (not_le_of_gt
    (lt_trans (mul_lt_mul_of_pos_left beats (add_pos w.pc w.pd))
      (mul_lt_mul_of_pos_right mw positive))) w.m2

/-- A positive left term in a mass comparison forces a strict loss. -/
theorem loss {u v x y : ℝ} (hu : 0 < u) (hv : 0 < v) (hx : 0 < x)
    (h : u * x ≤ v * (-y)) : 0 < -y :=
  pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos hu hx) h) hv.le

/-- No sign assignment at missing coordinates is an input. -/
theorem excludes (s : Core p a b c d) (w : Mass p a b c d wa wb wc wd) : False := by
  have gc := gain_three s w
  have gd := loss w.pc w.pd gc w.m3
  have d3 : -g3 p d < p.g * (a 4 - d 4) := by
    have ar := s.aR3
    simp only [g3, s.a2, s.a5, s.d2, s.d3] at ar ⊢
    linarith only [ar, s.a3, mul_nonneg p.hh s.d5.le]
  have ad := pos_of_mul_pos_right (lt_trans gd d3) p.hg
  have hg := pos_of_mul_pos_left (lt_trans gd d3) ad.le
  have c3 : p.g * (c 4 - a 4) < g3 p c := by
    have ar := s.aR3
    simp only [g3, s.a2, s.a5, s.c2, s.c3] at ar ⊢
    linarith only [ar, s.a3, mul_nonneg p.hh s.c5.le]
  have cd : 0 < c 4 - d 4 := by
    by_contra bad
    have h4 := le_of_not_gt bad
    have h5 : c 5 ≤ d 5 := by
      have cr := s.cR5
      have dr := s.dR5
      simp only [g5, s.c1, s.c2, s.d2] at cr dr
      linarith only [cr, dr, mul_nonneg p.hn s.d1.le,
        mul_nonpos_of_nonneg_of_nonpos p.hp h4]
    simp only [g3, s.c2, s.c3, s.d2, s.d3] at gc gd
    linarith only [gc, gd, mul_nonpos_of_nonneg_of_nonpos p.hg h4,
      mul_le_mul_of_nonneg_left h5 p.hh]
  have a1 : p.d * d 5 < g1 p a := by
    have dr := s.dR1
    simp only [g1, s.a1, s.a5] at dr ⊢
    linarith only [dr, s.d1, mul_nonneg p.hu ad.le]
  have c1 : -g1 p c < p.d * (c 5 - d 5) := by
    have dr := s.dR1
    simp only [g1, s.c1] at dr ⊢
    linarith only [dr, s.d1, mul_nonneg p.hu cd.le]
  have h1 := loss w.pa w.pc (lt_of_le_of_lt (mul_nonneg p.hd s.d5.le) a1) w.m1
  have dc5 := pos_of_mul_pos_right (lt_trans h1 c1) p.hd
  have hd := pos_of_mul_pos_left (lt_trans h1 c1) dc5.le
  have dc0 : 0 < c 0 - d 0 := by
    have cr := s.cR4
    have dr := s.dR4
    simp only [g4, s.c2, s.c3, s.d2, s.d3] at cr dr
    apply pos_of_mul_pos_right _ p.hj
    linarith only [cr, dr, cd, mul_nonneg p.hm dc5.le]
  have d0 : p.b * (c 4 - d 4) < g0 p d := by
    have cr := s.cR0
    simp only [g0, s.c1] at cr ⊢
    linarith only [cr, dc0, mul_nonneg p.ha s.d1.le, mul_nonneg p.hc dc5.le]
  have b0 : -g0 p b < p.b * (b 4 - c 4) := by
    have cr := s.cR0
    simp only [g0, s.c1, s.b0, s.b5] at cr ⊢
    linarith only [cr, s.c0, mul_nonneg p.ha s.b1, mul_nonneg p.hc s.c5.le]
  have h0 := loss w.pd w.pb (lt_of_le_of_lt (mul_nonneg p.hb cd.le) d0) w.m0
  have cb := pos_of_mul_pos_right (lt_trans h0 b0) p.hb
  have hb := pos_of_mul_pos_left (lt_trans h0 b0) cb.le
  have b5 : p.p * (b 4 - c 4) < g5 p b := by
    have cr := s.cR5
    simp only [g5, s.c1, s.c2, s.b5] at cr ⊢
    linarith only [cr, s.c5, mul_nonneg p.hn s.b1, mul_nonneg p.hv s.b2.le]
  have a5 : -g5 p a < p.p * (c 4 - a 4) := by
    have cr := s.cR5
    simp only [g5, s.c1, s.c2, s.a1, s.a2, s.a5] at cr ⊢
    linarith only [cr, s.c5]
  have h5 := loss w.pb w.pa (lt_of_le_of_lt (mul_nonneg p.hp cb.le) b5) w.m5
  have ac := pos_of_mul_pos_right (lt_trans h5 a5) p.hp
  have hp := pos_of_mul_pos_left (lt_trans h5 a5) ac.le
  have mw := weight_bound w.pa w.pb w.pc w.pd hp hb hg (sub_pos.mp ac)
    w.m0 w.m5 w.m3 d0 b0 b5 a5 c3 d3
  have gap := double_gap (lt_trans (lt_add_of_pos_right wc w.pd) mw) w.pc s.d5 hd w.m1 a1 c1
  exact finish s w mw (lt_trans (sub_pos.mp ac) (sub_pos.mp cb)) (sub_pos.mp ad)
    (sub_pos.mp cd) (sub_pos.mp ac) gap

open Lean Elab Command in
run_cmd do
  for decl in #[``gain_three, ``weight_bound, ``double_gap, ``finish, ``loss, ``excludes] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Nested
