import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Local scalar exclusion for canonical profile 562909610:540100400.
The hypotheses below are the literal resident equations, physical population
bounds, and saturated weighted rows of the selected faces. They do not assume
the strict comparisons proved here. Identification of these equations with
the canonical matrix, support enumeration, and the dynamical bridge are
separate from this module.
-/
namespace Maths.SixSpeciesClassification.Profile562Exclusion

structure Coefficients where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  g : ℝ
  h : ℝ
  i : ℝ
  j : ℝ
  k : ℝ
  l : ℝ
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hd : 0 < d
  he : 0 < e
  hf : 0 < f
  hg : 0 < g
  hh : 0 < h
  hi : 0 < i
  hj : 0 < j
  hk : 0 < k
  hl : 0 < l

/-- Fixed faces 23 and 53, and the actual average of terminals 44,45,60.
The retained terminal row four is weak, and u may be negative. -/
structure Geometry (p : Coefficients) where
  vA : ℝ
  V : ℝ
  t : ℝ
  C0 : ℝ
  G : ℝ
  U : ℝ
  K : ℝ
  E : ℝ
  X : ℝ
  u : ℝ
  v : ℝ
  w : ℝ
  Z0 : ℝ
  L : ℝ
  fixedA : (1 + p.c * p.i) * vA = p.h * (p.a * (p.d + p.e) + p.b) + p.j
  fixedG : G = 1 + p.f * p.c * vA + p.g * (p.d + p.e)
  fixedU : U = p.k - 1 - p.l * vA
  fixedV : (1 + p.l * (p.h * (p.a * p.e + p.b) + p.j)) * V =
    p.h * p.a * p.d + p.i + (p.h * (p.a * p.e + p.b) + p.j) * p.k
  fixed5 : t = -p.k + p.l * V
  fixedE : E = p.f - 1 - p.g * (p.d - p.e * t)
  fixedK : K = 1 + p.c * V
  fixed0 : C0 = 1 + p.a * (p.d - p.e * t) - p.b * t
  fixed4 : p.h * (C0 - 1) + p.i - V - p.j * t = 0
  physicalC5 : -1 < t
  resident3 : u = p.g * X - p.f
  resident2 : X = -p.d * u + p.e * w
  resident5 : p.l * v = w + p.k * u
  physical3 : -1 < u
  physical5 : w < 1
  population0 : 0 ≤ Z0
  retained4 : p.h * (Z0 - 1) + p.i + v + p.j * w ≤ 0
  growth0 : L = 1 - Z0 + p.a * X + p.b * w

def loss1 (p : Coefficients) (q : Geometry p) : ℝ := p.c * q.v - 1

/-- A positive incoming weighted rate forces a positive opposing rate. -/
theorem opposing_positive (A B x y : ℝ) (hA : 0 < A) (hx : 0 < x)
    (hy : 0 < y) (hrow : A * x ≤ B * y) : 0 < B := by
  exact (mul_pos_iff_of_pos_right hy).mp (lt_of_lt_of_le (mul_pos hA hx) hrow)

theorem fixed_signs (p : Coefficients) (q : Geometry p) :
    0 < q.vA ∧ 0 < q.V ∧ p.g * (p.d + p.e) < q.G ∧ 0 < q.G ∧ 0 < q.K := by
  have ha := p.ha; have hb := p.hb; have hc := p.hc; have hd := p.hd
  have he := p.he; have hf := p.hf; have hg := p.hg; have hh := p.hh
  have hi := p.hi; have hj := p.hj; have hk := p.hk; have hl := p.hl
  have hvA : 0 < q.vA := by
    apply (mul_pos_iff_of_pos_left (show 0 < 1 + p.c * p.i by positivity)).mp
    rw [q.fixedA]; positivity
  have hV : 0 < q.V := by
    apply (mul_pos_iff_of_pos_left
      (show 0 < 1 + p.l * (p.h * (p.a * p.e + p.b) + p.j) by positivity)).mp
    rw [q.fixedV]; positivity
  have hG : p.g * (p.d + p.e) < q.G := by
    rw [q.fixedG]
    have hp : 0 < p.f * p.c * q.vA := by positivity
    linarith only [hp]
  refine ⟨hvA, hV, hG, ?_, ?_⟩
  · exact lt_trans (by positivity) hG
  · rw [q.fixedK]; positivity

structure TerminalSigns (p : Coefficients) (q : Geometry p) : Prop where
  v_pos : 0 < q.v
  w_pos : 0 < q.w
  X_pos : 0 < q.X
  u_upper : p.d * q.u < p.e
  h_bound : 1 + p.c * p.i < p.c * p.h
  L_pos : 0 < q.L
  gain_gap : p.a * q.E < p.g * q.L
  ratio_gap : loss1 p q * (p.k - 1) < q.K * (q.w + p.k * q.u)

/-- Terminal signs and both strict comparisons follow from the actual
resident equations and the two saturated-row sign consequences. -/
theorem terminal_signs (p : Coefficients) (q : Geometry p)
    (hE : 0 < q.E) (hM : 0 < loss1 p q) : TerminalSigns p q := by
  have ha := p.ha; have hb := p.hb; have hc := p.hc; have hd := p.hd
  have he := p.he; have hf := p.hf; have hg := p.hg; have hh := p.hh
  have hi := p.hi; have hj := p.hj; have hk := p.hk; have hl := p.hl
  obtain ⟨hvA, hV, hGbound, hG, hK⟩ := fixed_signs p q
  have hcv : 1 < p.c * q.v := by simpa [loss1] using (sub_pos.mp hM)
  have hv : 0 < q.v :=
    (mul_pos_iff_of_pos_left hc).mp (lt_trans (by norm_num) hcv)
  have hwEq : (1 + p.d * p.g + p.e * p.g * p.k) * q.w =
      p.l * q.v * (1 + p.d * p.g) + p.k * p.f := by
    have h1 := congrArg (fun z => (1 + p.d * p.g) * z) q.resident5
    have h2 := congrArg (fun z => p.k * z) q.resident3
    have h3 := congrArg (fun z => p.k * p.g * z) q.resident2
    nlinarith only [h1, h2, h3]
  have hw : 0 < q.w := by
    apply (mul_pos_iff_of_pos_left
      (show 0 < 1 + p.d * p.g + p.e * p.g * p.k by positivity)).mp
    rw [hwEq]; positivity
  have hXeq : (1 + p.d * p.g) * q.X = p.d * p.f + p.e * q.w := by
    have h1 := congrArg (fun z => p.d * z) q.resident3
    nlinarith only [h1, q.resident2]
  have hX : 0 < q.X := by
    apply (mul_pos_iff_of_pos_left (show 0 < 1 + p.d * p.g by positivity)).mp
    rw [hXeq]; positivity
  have hu : p.d * q.u < p.e := by
    have hs := mul_lt_mul_of_pos_left q.physical5 he
    linarith only [q.resident2, hX, hs]
  have hZ : q.Z0 < 1 := by
    have hp : 0 < p.i + q.v + p.j * q.w := by positivity
    have hs : p.h * (q.Z0 - 1) < 0 := by linarith only [q.retained4, hp]
    by_contra hn
    have hz : 0 ≤ q.Z0 - 1 := sub_nonneg.mpr (le_of_not_gt hn)
    have hp0 := mul_nonneg (le_of_lt hh) hz
    linarith only [hp0, hs]
  have hhiv : p.i + q.v < p.h := by
    have hn : 0 ≤ p.h * q.Z0 := mul_nonneg (le_of_lt hh) q.population0
    have hp : 0 < p.j * q.w := mul_pos hj hw
    nlinarith only [q.retained4, hn, hp]
  have hbound : 1 + p.c * p.i < p.c * p.h := by
    have hs := mul_lt_mul_of_pos_left hhiv hc
    nlinarith only [hs, hcv]
  have hL : 0 < q.L := by
    rw [q.growth0]
    have hs : 0 < 1 - q.Z0 := sub_pos.mpr hZ
    positivity
  let delta := q.X - (p.d - p.e * q.t)
  let W := q.t + q.w
  have hdEq : p.g * delta = q.E + 1 + q.u := by
    dsimp [delta]; nlinarith only [q.fixedE, q.resident3]
  have hdelta : 0 < delta := by
    apply (mul_pos_iff_of_pos_left hg).mp
    rw [hdEq]; linarith only [hE, q.physical3]
  have hWEq : p.e * W = delta + p.d * (1 + q.u) := by
    dsimp [W, delta]; nlinarith only [q.resident2]
  have hW : 0 < W := by
    apply (mul_pos_iff_of_pos_left he).mp
    rw [hWEq]
    have hp : 0 < 1 + q.u := by linarith only [q.physical3]
    positivity
  have hC0 : 0 < q.C0 - q.Z0 := by
    have hp : 0 < q.V + q.v + p.j * W := by positivity
    have heq : p.h * (q.C0 - q.Z0) = q.V + q.v + p.j * W -
        (p.h * (q.Z0 - 1) + p.i + q.v + p.j * q.w) := by
      dsimp [W]; nlinarith only [q.fixed4]
    apply (mul_pos_iff_of_pos_left hh).mp
    rw [heq]; linarith only [hp, q.retained4]
  have hLdelta : p.a * delta < q.L := by
    have heq : q.L = (q.C0 - q.Z0) + p.a * delta + p.b * W := by
      dsimp [delta, W]; nlinarith only [q.fixed0, q.growth0]
    have hp : 0 < p.b * W := mul_pos hb hW
    linarith only [heq, hp, hC0]
  have hgdelta : q.E < p.g * delta := by
    rw [hdEq]; linarith only [q.physical3]
  have hgap : p.a * q.E < p.g * q.L := by
    have h1 := mul_lt_mul_of_pos_left hgdelta ha
    have h2 := mul_lt_mul_of_pos_left hLdelta hg
    nlinarith only [h1, h2]
  have hratio : loss1 p q * (p.k - 1) < q.K * (q.w + p.k * q.u) := by
    have hp : 0 < p.l * (q.v + q.V) + loss1 p q * (q.t + 1) := by
      have ht : 0 < q.t + 1 := by linarith only [q.physicalC5]
      positivity
    have heq : q.K * (q.w + p.k * q.u) - loss1 p q * (p.k - 1) =
        p.l * (q.v + q.V) + loss1 p q * (q.t + 1) := by
      rw [← q.resident5, q.fixedK, q.fixed5]; unfold loss1; ring
    exact sub_pos.mp (heq ▸ hp)
  exact ⟨hv, hw, hX, hu, hbound, hL, hgap, hratio⟩

structure Face58 (p : Coefficients) (w y u : ℝ) : Prop where
  resident4 : (1 + p.c * p.i) * y = p.j * w - p.h
  physical1 : 0 < 1 + p.c * y
  resident3 : u = p.f * p.c * y - p.g
  resident5 : -w = p.k * u + p.l * y

/-- Actual support 58 acquires both strict signs from physical species one
and the bound already forced by the terminal average. -/
theorem face58_signs (p : Coefficients) (w y u : ℝ) (s : Face58 p w y u)
    (hh : 1 + p.c * p.i < p.c * p.h) :
    0 < w ∧ u < 0 ∧ 1 < 1 - p.d * u + p.e * w := by
  have hc := p.hc; have hi := p.hi; have hj := p.hj; have hk := p.hk
  have hl := p.hl; have hf := p.hf; have hg := p.hg; have hd := p.hd; have he := p.he
  have hQ : 0 < 1 + p.c * p.i := by positivity
  have hphysical := mul_pos hQ s.physical1
  have hrow := congrArg (fun z => p.c * z) s.resident4
  have hwscaled : 0 < (p.c * p.j) * w := by nlinarith only [hphysical, hrow, hh]
  have hw : 0 < w := (mul_pos_iff_of_pos_left (mul_pos hc hj)).mp hwscaled
  have hu : u < 0 := by
    by_contra hn
    have hu0 : 0 ≤ u := le_of_not_gt hn
    have hku : 0 ≤ p.k * u := mul_nonneg (le_of_lt hk) hu0
    have hy : y < 0 := by
      by_contra hyn
      have hly : 0 ≤ p.l * y := mul_nonneg (le_of_lt hl) (le_of_not_gt hyn)
      linarith only [s.resident5, hw, hku, hly]
    have hfy : p.f * p.c * y < 0 := mul_neg_of_pos_of_neg (mul_pos hf hc) hy
    linarith only [s.resident3, hfy, hg, hu0]
  refine ⟨hw, hu, ?_⟩
  have hdu : 0 < p.d * (-u) := mul_pos hd (neg_pos.mpr hu)
  have hew : 0 < p.e * w := mul_pos he hw
  nlinarith only [hdu, hew]

/-- Actual normalized weights for middle subsets of 26,30,58. Resident
equations and the weak retained row two are the only mean-row hypotheses. -/
structure FirstMiddle (p : Coefficients) where
  zeta : ℝ
  tau : ℝ
  uB : ℝ
  yB : ℝ
  H : ℝ
  LB : ℝ
  r26 : ℝ
  r30 : ℝ
  r58 : ℝ
  w58 : ℝ
  y58 : ℝ
  u58 : ℝ
  r26_nonneg : 0 ≤ r26
  r30_nonneg : 0 ≤ r30
  r58_nonneg : 0 ≤ r58
  total : r26 + r30 + r58 = 1
  tau_eq : tau = r26 + r30 + r58 * w58
  selected58 : 0 < r58 → Face58 p w58 y58 u58
  resident3 : uB = p.f * p.c * yB - p.g * zeta
  retained2 : zeta - p.d * uB + p.e * tau ≤ 0
  loss0 : H = p.a * zeta - p.b * tau - 1
  growth5 : LB = tau + p.k * uB + p.l * yB

theorem middle_tau_positive (p : Coefficients) (s : FirstMiddle p)
    (hh : 1 + p.c * p.i < p.c * p.h) : 0 < s.tau := by
  by_cases hs : 0 < s.r58
  · have hw := (face58_signs p s.w58 s.y58 s.u58 (s.selected58 hs) hh).1
    have hp := mul_pos hs hw
    linarith only [s.tau_eq, s.r26_nonneg, s.r30_nonneg, hp]
  · have hz : s.r58 = 0 := le_antisymm (le_of_not_gt hs) s.r58_nonneg
    have ht : s.tau = 1 := by
      have h1 := s.tau_eq
      have h2 := s.total
      simp only [hz, zero_mul, add_zero] at h1 h2
      exact h1.trans h2
    rw [ht]; norm_num

/-- A positive telescoping decomposition composes the three comparisons
without division or an assumed final product gap. -/
theorem composed_gap (G B LB Z D K L M A E H U : ℝ)
    (hG : 0 < G) (hK : 0 < K) (hL : 0 < L) (hZ : 0 < Z)
    (hM : 0 < M) (hA : 0 < A) (hE : 0 < E) (hH : 0 < H)
    (hB : B < LB) (hcore : Z * D < G * B)
    (hratio : M * A < K * D) (hgain : E * H < Z * L) (hU : U < A) :
    U * E * M * H < G * LB * K * L := by
  have h1 := sub_pos.mpr hB; have h2 := sub_pos.mpr hcore
  have h3 := sub_pos.mpr hratio; have h4 := sub_pos.mpr hgain
  have h5 := sub_pos.mpr hU
  have hp : 0 < G * (LB - B) * K * L + (G * B - Z * D) * K * L +
      Z * L * (K * D - M * A) + M * A * (Z * L - E * H) +
      M * E * H * (A - U) := by positivity
  nlinarith only [hp]

theorem four_rows_contradiction (G LB K L U E M H aa ab ac ad : ℝ)
    (_hG : 0 < G) (hLB : 0 < LB) (hK : 0 < K) (hL : 0 < L)
    (hU : 0 < U) (hE : 0 < E) (hM : 0 < M) (_hH : 0 < H)
    (haa : 0 < aa) (hab : 0 < ab) (hac : 0 < ac) (had : 0 < ad)
    (row3 : G * aa ≤ E * ac) (row5 : LB * ab ≤ U * aa)
    (row1 : K * ac ≤ M * ad) (row0 : L * ad ≤ H * ab)
    (hgap : U * E * M * H < G * LB * K * L) : False := by
  have h35 := mul_le_mul row3 row5 (show 0 ≤ LB * ab by positivity)
    (show 0 ≤ E * ac by positivity)
  have h10 := mul_le_mul row1 row0 (show 0 ≤ L * ad by positivity)
    (show 0 ≤ M * ad by positivity)
  have hall := mul_le_mul h35 h10 (show 0 ≤ (K * ac) * (L * ad) by positivity)
    (show 0 ≤ (E * ac) * (U * aa) by positivity)
  have hp := mul_lt_mul_of_pos_right hgap (show 0 < aa * ab * ac * ad by positivity)
  nlinarith only [hall, hp]

/-- The entire first sector is impossible. All essential loss/gain signs,
the positive mean offset, and the final strict product are derived inside. -/
theorem no_saturated_first (p : Coefficients) (q : Geometry p) (s : FirstMiddle p)
    (aa ab ac ad : ℝ) (haa : 0 < aa) (hab : 0 < ab) (hac : 0 < ac) (had : 0 < ad)
    (row3 : q.G * aa ≤ q.E * ac) (row5 : s.LB * ab ≤ q.U * aa)
    (row1 : q.K * ac ≤ loss1 p q * ad) (row0 : q.L * ad ≤ s.H * ab) : False := by
  have ha := p.ha; have hb := p.hb; have hc := p.hc; have hd := p.hd
  have he := p.he; have hf := p.hf; have hg := p.hg; have hk := p.hk; have hl := p.hl
  obtain ⟨hvA, hV, hGbound, hG, hK⟩ := fixed_signs p q
  have hE := opposing_positive q.G q.E aa ac hG haa hac row3
  have hM := opposing_positive q.K (loss1 p q) ac ad hK hac had row1
  have ts := terminal_signs p q hE hM
  have htau := middle_tau_positive p s ts.h_bound
  have hH := opposing_positive q.L s.H ad ab ts.L_pos had hab row0
  have hzeta : 0 < s.zeta := by
    have hp : 0 < p.b * s.tau := mul_pos hb htau
    have hs : 0 < p.a * s.zeta := by linarith only [s.loss0, hH, hp]
    exact (mul_pos_iff_of_pos_left ha).mp hs
  have huB : 0 < s.uB := by
    have hp : 0 < p.e * s.tau := mul_pos he htau
    have hs : 0 < p.d * s.uB := by linarith only [s.retained2, hzeta, hp]
    exact (mul_pos_iff_of_pos_left hd).mp hs
  have hyB : 0 < s.yB := by
    have hp : 0 < p.g * s.zeta := mul_pos hg hzeta
    have hs : 0 < (p.f * p.c) * s.yB := by linarith only [s.resident3, huB, hp]
    exact (mul_pos_iff_of_pos_left (mul_pos hf hc)).mp hs
  have hLBbound : s.tau + p.k * s.uB < s.LB := by
    have hp := mul_pos hl hyB
    linarith only [s.growth5, hp]
  have hLB : 0 < s.LB := lt_trans (by positivity) hLBbound
  have hU := opposing_positive s.LB q.U ab aa hLB hab haa row5
  have hUbound : q.U < p.k - 1 := by
    have hp := mul_pos hl hvA
    linarith only [q.fixedU, hp]
  have hk1 : 0 < p.k - 1 := lt_trans hU hUbound
  have hgain : q.E * s.H < (p.g * s.zeta) * q.L := by
    have hupper : 0 < p.a * s.zeta - s.H := by
      have hp := mul_pos hb htau
      linarith only [s.loss0, hp]
    have hp : 0 < s.zeta * (p.g * q.L - p.a * q.E) +
        q.E * (p.a * s.zeta - s.H) := by
      have hs := sub_pos.mpr ts.gain_gap
      positivity
    nlinarith only [hp]
  have hGu : p.g * s.zeta * (1 + q.u) < q.G * s.uB := by
    have hgain := sub_pos.mpr hGbound
    have hrow : 0 ≤ p.d * s.uB - s.zeta - p.e * s.tau := by linarith only [s.retained2]
    have hupper : 0 < p.e - p.d * q.u := sub_pos.mpr ts.u_upper
    have hp : 0 < p.d * (q.G - p.g * (p.d + p.e)) * s.uB +
        p.g * (p.d + p.e) * (p.d * s.uB - s.zeta - p.e * s.tau) +
        p.g * (p.d + p.e) * p.e * s.tau + p.g * s.zeta * (p.e - p.d * q.u) := by positivity
    have hs : 0 < p.d * (q.G * s.uB - p.g * s.zeta * (1 + q.u)) := by
      nlinarith only [hp]
    exact sub_pos.mp ((mul_pos_iff_of_pos_left hd).mp hs)
  have hcore : (p.g * s.zeta) * (q.w + p.k * q.u) < q.G * (s.tau + p.k * s.uB) := by
    have hdiff := sub_pos.mpr hGu
    have hkw : 0 < p.k - q.w := by linarith only [hk1, q.physical5]
    have hp : 0 < q.G * s.tau + p.k * (q.G * s.uB - p.g * s.zeta * (1 + q.u)) +
        p.g * s.zeta * (p.k - q.w) := by positivity
    nlinarith only [hp]
  have hgap := composed_gap q.G (s.tau + p.k * s.uB) s.LB (p.g * s.zeta)
    (q.w + p.k * q.u) q.K q.L (loss1 p q) (p.k - 1) q.E s.H q.U
    hG hK ts.L_pos (mul_pos hg hzeta) hM hk1 hE hH
    hLBbound hcore ts.ratio_gap hgain hUbound
  exact four_rows_contradiction q.G s.LB q.K q.L q.U q.E (loss1 p q) s.H aa ab ac ad
    hG hLB hK ts.L_pos hU hE hM hH haa hab hac had row3 row5 row1 row0 hgap

structure SecondMiddle (p : Coefficients) where
  u27 : ℝ
  y27 : ℝ
  L27 : ℝ
  Z : ℝ
  w58 : ℝ
  y58 : ℝ
  u58 : ℝ
  H58 : ℝ
  K58 : ℝ
  resident27 : u27 = p.f * p.c * y27 - p.g
  growth27 : L27 = 1 + p.k * u27 + p.l * y27
  loss27 : Z = p.d * u27 - 1 - p.e
  loss58 : H58 = p.a - p.b * w58 - 1
  growth58 : K58 = 1 - p.d * u58 + p.e * w58

theorem five_rows_contradiction (G LB K58 K L U E Z M H aa ab ah ac ad : ℝ)
    (_hG : 0 < G) (hLB : 0 < LB) (hK58 : 0 < K58) (hK : 0 < K) (hL : 0 < L)
    (hU : 0 < U) (hE : 0 < E) (hZ : 0 < Z) (hM : 0 < M) (_hH : 0 < H)
    (haa : 0 < aa) (hab : 0 < ab) (hah : 0 < ah) (hac : 0 < ac) (had : 0 < ad)
    (row3 : G * aa ≤ E * ac) (row5 : LB * ab ≤ U * aa)
    (row2 : K58 * ah ≤ Z * ab) (row1 : K * ac ≤ M * ad) (row0 : L * ad ≤ H * ah)
    (hgap : U * (E * Z) * M * H < (G * K58) * LB * K * L) : False := by
  have h35 := mul_le_mul row3 row5 (show 0 ≤ LB * ab by positivity)
    (show 0 ≤ E * ac by positivity)
  have h21 := mul_le_mul row2 row1 (show 0 ≤ K * ac by positivity)
    (show 0 ≤ Z * ab by positivity)
  have hfour := mul_le_mul h35 h21 (show 0 ≤ (K58 * ah) * (K * ac) by positivity)
    (show 0 ≤ (E * ac) * (U * aa) by positivity)
  have hall := mul_le_mul hfour row0 (show 0 ≤ L * ad by positivity)
    (show 0 ≤ ((E * ac) * (U * aa)) * ((Z * ab) * (M * ad)) by positivity)
  have hp := mul_lt_mul_of_pos_right hgap (show 0 < aa * ab * ah * ac * ad by positivity)
  nlinarith only [hall, hp]

/-- The second sector includes either singleton and the pair 27,58: their
masses may initially be zero. Saturation first forces both positive, then
derives every rate sign and the five-row contradiction. -/
theorem no_saturated_second (p : Coefficients) (q : Geometry p) (s : SecondMiddle p)
    (aa ab ah ac ad : ℝ) (haa : 0 < aa) (hab0 : 0 ≤ ab) (hah0 : 0 ≤ ah)
    (hac : 0 < ac) (had : 0 < ad)
    (physical58 : 0 < ah → Face58 p s.w58 s.y58 s.u58)
    (row3 : q.G * aa ≤ q.E * ac) (row5 : s.L27 * ab ≤ q.U * aa)
    (row2 : s.K58 * ah ≤ s.Z * ab) (row1 : q.K * ac ≤ loss1 p q * ad)
    (row0 : q.L * ad ≤ s.H58 * ah) : False := by
  have ha := p.ha; have hb := p.hb; have hc := p.hc; have hd := p.hd
  have he := p.he; have hf := p.hf; have hg := p.hg; have hk := p.hk; have hl := p.hl
  obtain ⟨hvA, hV, hGbound, hG, hK⟩ := fixed_signs p q
  have hE := opposing_positive q.G q.E aa ac hG haa hac row3
  have hM := opposing_positive q.K (loss1 p q) ac ad hK hac had row1
  have ts := terminal_signs p q hE hM
  have hah : 0 < ah := by
    by_contra hn
    have hz : ah = 0 := le_antisymm (le_of_not_gt hn) hah0
    have hp := mul_pos ts.L_pos had
    rw [hz, mul_zero] at row0
    linarith only [hp, row0]
  obtain ⟨hw58, hu58, hK58raw⟩ := face58_signs p s.w58 s.y58 s.u58 (physical58 hah) ts.h_bound
  have hK58bound : 1 < s.K58 := by simpa [s.growth58] using hK58raw
  have hK58 : 0 < s.K58 := lt_trans (by norm_num) hK58bound
  have hab : 0 < ab := by
    by_contra hn
    have hz : ab = 0 := le_antisymm (le_of_not_gt hn) hab0
    have hp := mul_pos hK58 hah
    rw [hz, mul_zero] at row2
    linarith only [hp, row2]
  have hZ := opposing_positive s.K58 s.Z ah ab hK58 hah hab row2
  have hH := opposing_positive q.L s.H58 ad ah ts.L_pos had hah row0
  have hu27 : 0 < s.u27 := by
    have hs : 0 < p.d * s.u27 := by linarith only [s.loss27, hZ, he]
    exact (mul_pos_iff_of_pos_left hd).mp hs
  have hy27 : 0 < s.y27 := by
    have hs : 0 < (p.f * p.c) * s.y27 := by linarith only [s.resident27, hu27, hg]
    exact (mul_pos_iff_of_pos_left (mul_pos hf hc)).mp hs
  have hL27bound : 1 + p.k * s.u27 < s.L27 := by
    have hp := mul_pos hl hy27
    linarith only [s.growth27, hp]
  have hL27 : 0 < s.L27 := lt_trans (by positivity) hL27bound
  have hU := opposing_positive s.L27 q.U ab aa hL27 hab haa row5
  have hUbound : q.U < p.k - 1 := by
    have hp := mul_pos hl hvA
    linarith only [q.fixedU, hp]
  have hk1 : 0 < p.k - 1 := lt_trans hU hUbound
  have hgain : (q.E * s.Z) * s.H58 < (p.g * s.Z) * q.L := by
    have hupper : 0 < p.a - s.H58 := by
      have hp := mul_pos hb hw58
      linarith only [s.loss58, hp]
    have hp : 0 < s.Z * (p.g * q.L - p.a * q.E) +
        q.E * s.Z * (p.a - s.H58) := by
      have hs := sub_pos.mpr ts.gain_gap
      positivity
    nlinarith only [hp]
  have hGu : p.g * s.Z * (1 + q.u) < (q.G * s.K58) * s.u27 := by
    have h1 : p.g * (p.d + p.e) < q.G * s.K58 := by
      have hp := mul_lt_mul_of_pos_left hK58bound hG
      nlinarith only [hGbound, hp]
    have h2 := mul_lt_mul_of_pos_right h1 hu27
    have hupper : 0 < p.e - p.d * q.u := sub_pos.mpr ts.u_upper
    have hZbound : 0 < p.d * s.u27 - s.Z := by linarith only [s.loss27, he]
    have hp : 0 < p.g * (p.d + p.e) * (p.d * s.u27 - s.Z) +
        p.g * s.Z * (p.e - p.d * q.u) := by positivity
    have hs : 0 < p.d * (p.g * (p.d + p.e) * s.u27 - p.g * s.Z * (1 + q.u)) := by
      nlinarith only [hp]
    have h3 := sub_pos.mp ((mul_pos_iff_of_pos_left hd).mp hs)
    exact lt_trans h3 h2
  have hcore : (p.g * s.Z) * (q.w + p.k * q.u) <
      (q.G * s.K58) * (1 + p.k * s.u27) := by
    have hdiff := sub_pos.mpr hGu
    have hkw : 0 < p.k - q.w := by linarith only [hk1, q.physical5]
    have hp : 0 < q.G * s.K58 +
        p.k * (q.G * s.K58 * s.u27 - p.g * s.Z * (1 + q.u)) +
        p.g * s.Z * (p.k - q.w) := by positivity
    nlinarith only [hp]
  have hgap := composed_gap (q.G * s.K58) (1 + p.k * s.u27) s.L27 (p.g * s.Z)
    (q.w + p.k * q.u) q.K q.L (loss1 p q) (p.k - 1) (q.E * s.Z) s.H58 q.U
    (mul_pos hG hK58) hK ts.L_pos (mul_pos hg hZ) hM hk1 (mul_pos hE hZ) hH
    hL27bound hcore ts.ratio_gap hgain hUbound
  exact five_rows_contradiction q.G s.L27 s.K58 q.K q.L q.U q.E s.Z (loss1 p q) s.H58
    aa ab ah ac ad hG hL27 hK58 hK ts.L_pos hU hE hZ hM hH
    haa hab hah hac had row3 row5 row2 row1 row0 hgap

#print axioms fixed_signs
#print axioms terminal_signs
#print axioms face58_signs
#print axioms middle_tau_positive
#print axioms composed_gap
#print axioms no_saturated_first
#print axioms no_saturated_second
end Maths.SixSpeciesClassification.Profile562Exclusion
