import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The actual u/v extension (w = 0) local exclusion

This module proves the contradiction from explicit physical-population and
resident-row equations. In particular the eight growth signs, the source
alternative, and all four strict comparisons are conclusions, not hypotheses.
The literal matrix-to-equations calculation, the finite support-mask binding,
complete root coverage, and the dynamical implication are separate layers.
-/
namespace Maths.SixSpeciesClassification.ProfileAUVExclusion

structure Parameters where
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
  u : ℝ
  v : ℝ

structure Positive (p : Parameters) : Prop where
  a : 0 < p.a
  b : 0 < p.b
  c : 0 < p.c
  d : 0 < p.d
  e : 0 < p.e
  f : 0 < p.f
  g : 0 < p.g
  h : 0 < p.h
  i : 0 < p.i
  j : 0 < p.j
  k : 0 < p.k
  l : 0 < p.l
  u : 0 ≤ p.u
  v : 0 ≤ p.v

namespace Parameters
def P (p : Parameters) : ℝ := 1 + p.a * p.d
def Q (p : Parameters) : ℝ := p.P + p.b * p.j
def K (p : Parameters) : ℝ := 1 + p.c * p.k
def H (p : Parameters) : ℝ := 1 + p.f * p.h + p.g * p.h * p.l
def theta (p : Parameters) : ℝ := p.c * p.l * p.h - p.u
def L (p : Parameters) : ℝ := p.K * (1 + p.f * p.h) + p.g * p.h * p.l + p.g * p.k * p.u
def M (p : Parameters) : ℝ := p.k + p.i * p.j * p.l
def N (p : Parameters) : ℝ := p.b * p.j * p.H + p.c * p.f * p.h * p.k +
  p.c * p.i * p.j * p.l + p.c * p.k + p.f * p.h + p.g * p.h * p.l + 1 +
  p.u * (p.g * p.k + p.j * p.i * (p.f + p.g * p.l))
def scale (p : Parameters) : ℝ := p.f * p.i * p.j * p.theta * p.k
end Parameters

/-- An actual source15 resident can coexist with neither other source when
the aggregate third row is nonpositive. Zero source weights are permitted. -/
theorem source_separation
    (f h i w7 w15 w23 s15 v23 F A3 A4 G3 : ℝ)
    (hf : 0 < f) (hh : 0 < h) (hi : 0 < i)
    (hw7 : 0 ≤ w7) (hw15 : 0 ≤ w15) (hw23 : 0 ≤ w23)
    (hv23 : 0 ≤ v23) (hphysical : 0 < w15 → 0 < s15)
    (hresident : (1 + f * h) * s15 = F)
    (hA3 : A3 = w15 * s15) (hA4 : A4 = w23 * v23)
    (hG3 : G3 = w7 * F + w23 * (F + i * v23))
    (hsat : G3 ≤ 0) : A3 = 0 ∨ (A4 = 0 ∧ G3 = 0) := by
  by_cases hz : w15 = 0
  · left
    rw [hA3, hz, zero_mul]
  · have hw15pos : 0 < w15 := lt_of_le_of_ne hw15 (Ne.symm hz)
    have hs15 : 0 < s15 := hphysical hw15pos
    have hF : 0 < F := by rw [← hresident]; positivity
    have hgain : 0 < F + i * v23 := by positivity
    have hfirst : 0 ≤ w7 * F := mul_nonneg hw7 (le_of_lt hF)
    have hsecond : 0 ≤ w23 * (F + i * v23) := mul_nonneg hw23 (le_of_lt hgain)
    have hzero7 : w7 = 0 := by
      by_contra hn
      have hp : 0 < w7 := lt_of_le_of_ne hw7 (Ne.symm hn)
      have hstrict : 0 < w7 * F := mul_pos hp hF
      linarith only [hsat, hG3, hsecond, hstrict]
    have hzero23 : w23 = 0 := by
      by_contra hn
      have hp : 0 < w23 := lt_of_le_of_ne hw23 (Ne.symm hn)
      have hstrict : 0 < w23 * (F + i * v23) := mul_pos hp hgain
      linarith only [hsat, hG3, hfirst, hstrict]
    right
    constructor
    · rw [hA4, hzero23, zero_mul]
    · rw [hG3, hzero7, hzero23, zero_mul, zero_mul, add_zero]

/-- The row3-compensated source comparison is derived from four resident
differences. It includes the weak boundary G3 = 0. -/
theorem source_comparison
    (a b d e f h i j u X T V R GA EB G3 : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (he : 0 < e)
    (hf : 0 < f) (hh : 0 < h) (hi : 0 < i) (hj : 0 < j) (hu : 0 ≤ u)
    (hX : 0 < X) (hEB : 0 < EB) (hG3 : G3 ≤ 0)
    (hr0 : (1 + a * d) * T = (a * e + u) * X + b * V)
    (hr4 : GA = j * T + V) (hr2 : EB = f * R - X)
    (hr3 : G3 = h * X + R - i * V) :
    0 < GA ∧ (1 + a * d + b * j) * EB < (1 + a * d) * f * i * GA := by
  have hid : (1 + a * d) * f * i * GA - (1 + a * d + b * j) * EB =
      (f * i * j * (a * e + u) + (1 + a * d + b * j) * (1 + f * h)) * X -
        (1 + a * d + b * j) * f * G3 := by
    linear_combination f * i * j * hr0 + (1 + a * d) * f * i * hr4 -
      (1 + a * d + b * j) * hr2 + (1 + a * d + b * j) * f * hr3
  have hnegative : 0 ≤ -G3 := neg_nonneg.mpr hG3
  have hgap : 0 < (1 + a * d) * f * i * GA - (1 + a * d + b * j) * EB := by
    rw [hid]
    have heq : (f * i * j * (a * e + u) + (1 + a * d + b * j) * (1 + f * h)) * X -
        (1 + a * d + b * j) * f * G3 =
        (f * i * j * (a * e + u) + (1 + a * d + b * j) * (1 + f * h)) * X +
        (1 + a * d + b * j) * f * (-G3) := by ring
    rw [heq]
    positivity
  have hscale : 0 < (1 + a * d) * f * i := by positivity
  have hright : 0 < (1 + a * d + b * j) * EB := by positivity
  have hGA : 0 < GA :=
    (mul_pos_iff_of_pos_left hscale).mp (by linarith only [hgap, hright])
  exact ⟨hGA, sub_pos.mp hgap⟩

/-- The cross-block comparison uses actual populations and the source
alternative, not an individually prescribed source invasion sign. -/
theorem cross_comparison
    (a b c d e f g h i k l u v T X R Z V A3 C3 Y GC UA G0 G3 : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (hi : 0 < i) (hk : 0 < k) (hl : 0 < l) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hZ : 0 < Z) (hV : 0 ≤ V) (hC3 : 0 < C3) (hUA : 0 < UA)
    (hG0 : G0 ≤ 0) (hG3 : G3 ≤ 0)
    (hshape : A3 = 0 ∨ (V = 0 ∧ G3 = 0)) (hR : R = C3 - A3)
    (hr2 : X = -f * R + g * Z) (hr3 : R = h * X - i * V + G3)
    (hr0 : G0 = T - a * Y + b * V + c * Z + u * X)
    (hr1 : GC = d * T + Y + e * X + v * Z) (hr5 : UA = k * T - l * R - Z) :
    0 < GC ∧ (1 + a * d) * UA < a * k * GC := by
  have hXid : (1 + f * h) * X = g * Z + f * i * V - f * G3 := by
    linear_combination hr2 - f * hr3
  have hnegative : 0 ≤ -G3 := neg_nonneg.mpr hG3
  have hXright : 0 < g * Z + f * i * V - f * G3 := by
    have heq : g * Z + f * i * V - f * G3 = g * Z + f * i * V + f * (-G3) := by ring
    rw [heq]
    positivity
  have hfh : 0 < 1 + f * h := by positivity
  have hX : 0 < X := (mul_pos_iff_of_pos_left hfh).mp (hXid ▸ hXright)
  have hRpos : 0 < R := by
    rcases hshape with hz | ⟨hv, hg3⟩
    · rw [hR, hz, sub_zero]
      exact hC3
    · have hid : (1 + f * h) * R = h * g * Z := by
        rw [hv, hg3] at hr3
        linear_combination h * hr2 + hr3
      exact (mul_pos_iff_of_pos_left hfh).mp (hid ▸ (by positivity))
  have hTgain : UA < k * T := by
    have hp : 0 < l * R + Z := by positivity
    linarith only [hr5, hp]
  have hT : 0 < T := (mul_pos_iff_of_pos_left hk).mp (lt_trans hUA hTgain)
  have hGCid : a * GC = (1 + a * d) * T + b * V + (c + a * v) * Z - G0 + (a * e + u) * X := by
    linear_combination a * hr1 + hr0
  have hres : 0 < b * V + (c + a * v) * Z - G0 + (a * e + u) * X := by
    have hn : 0 ≤ -G0 := neg_nonneg.mpr hG0
    have heq : b * V + (c + a * v) * Z - G0 + (a * e + u) * X = b * V + (c + a * v) * Z + (-G0) + (a * e + u) * X := by ring
    rw [heq]
    positivity
  have hGCbound : (1 + a * d) * T < a * GC := by linarith only [hGCid, hres]
  have hGC : 0 < GC := (mul_pos_iff_of_pos_left ha).mp
    (lt_trans (by positivity) hGCbound)
  have hfirst := mul_lt_mul_of_pos_left hTgain (show 0 < 1 + a * d by positivity)
  have hsecond := mul_lt_mul_of_pos_left hGCbound hk
  exact ⟨hGC, by nlinarith only [hfirst, hsecond]⟩

/-- Elimination of the actual terminal row equations retains the residual
G0. Its weak nonpositive sign is sufficient for the strict comparison. -/
theorem terminal_comparison (p : Parameters) (hp : Positive p)
    (T X W Y G0 GD VC : ℝ) (hW : 0 < W) (hY : 0 ≤ Y) (hG0 : G0 ≤ 0)
    (hr0 : p.K * T = p.a * Y + (p.b + p.c * p.l * p.i) * W - p.theta * X - G0)
    (hr4 : VC = -p.j * T - W)
    (hr2 : GD = p.H * X - p.i * (p.f + p.g * p.l) * W + p.g * p.k * T) :
    p.L * VC < p.j * p.theta * GD := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl,hu,hv⟩
  have hK : 0 < p.K := by unfold Parameters.K; positivity
  have hL : 0 < p.L := by unfold Parameters.L; positivity
  have hH : 0 < p.H := by unfold Parameters.H; positivity
  have hcoefficient : 0 < p.g * p.k * p.theta + p.L := by
    have hid : p.g * p.k * p.theta + p.L = p.K * p.H := by
      dsimp [Parameters.theta, Parameters.L, Parameters.K, Parameters.H]; ring
    rw [hid]; exact mul_pos hK hH
  have hN : 0 < p.N := by unfold Parameters.N Parameters.H; positivity
  have hid : p.K * (p.j * p.theta * GD - p.L * VC) =
      p.K * p.N * W + p.j * p.a * (p.g * p.k * p.theta + p.L) * Y -
      p.j * (p.g * p.k * p.theta + p.L) * G0 := by
    dsimp [Parameters.K, Parameters.L, Parameters.H, Parameters.N, Parameters.theta] at *
    linear_combination p.j * (p.c * p.l * p.h - p.u) * (1 + p.c * p.k) * hr2 -
      ((1 + p.c * p.k) * (1 + p.f * p.h) + p.g * p.h * p.l + p.g * p.k * p.u) *
        (1 + p.c * p.k) * hr4 +
      p.j * (p.g * p.k * (p.c * p.l * p.h - p.u) +
        ((1 + p.c * p.k) * (1 + p.f * p.h) + p.g * p.h * p.l + p.g * p.k * p.u)) * hr0
  have hnegative : 0 ≤ -G0 := neg_nonneg.mpr hG0
  have hscaled : 0 < p.K * (p.j * p.theta * GD - p.L * VC) := by
    rw [hid]
    have heq : p.K * p.N * W + p.j * p.a * (p.g * p.k * p.theta + p.L) * Y -
        p.j * (p.g * p.k * p.theta + p.L) * G0 =
        p.K * p.N * W + p.j * p.a * (p.g * p.k * p.theta + p.L) * Y +
        p.j * (p.g * p.k * p.theta + p.L) * (-G0) := by ring
    rw [heq]
    positivity
  exact sub_pos.mp ((mul_pos_iff_of_pos_left hK).mp hscaled)

/-- The last comparison follows directly from the three actual differences
between the two fixed faces. -/
theorem fixed_comparison (a b d j k i l c v T Z beta GB ID : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hj : 0 < j)
    (hk : 0 < k) (hi : 0 < i) (hl : 0 < l) (hc : 0 < c) (hv : 0 ≤ v) (hZ : 0 < Z)
    (hr5 : GB = (k + i * j * l) * T + Z) (hr1 : ID = d * T - beta - v * Z)
    (hr0 : c * Z = a * beta + (1 + b * j) * T) :
    a * (k + i * j * l) * ID < (1 + a * d + b * j) * GB := by
  have hid : (1 + a * d + b * j) * GB - a * (k + i * j * l) * ID =
      (1 + a * d + b * j + (c + a * v) * (k + i * j * l)) * Z := by
    linear_combination (1 + a * d + b * j) * hr5 -
      a * (k + i * j * l) * hr1 - (k + i * j * l) * hr0
  exact sub_pos.mp (hid ▸ (by positivity))

/-- The product of the four comparison constants strictly exceeds one,
written without division. -/
theorem comparison_constant (p : Parameters) (hp : Positive p) :
    p.scale < p.L * p.M := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl,hu,hv⟩
  have hL : 0 < p.L := by unfold Parameters.L Parameters.K; positivity
  have hgap : 0 < p.L * p.M - p.scale := by
    calc
      0 < p.k * p.L + p.i * p.j * p.l *
          (1 + p.f * p.h + p.c * p.k + p.g * p.h * p.l) +
          p.u * (p.g * p.k * p.i * p.j * p.l + p.f * p.i * p.j * p.k) := by positivity
      _ = p.L * p.M - p.scale := by
        dsimp [Parameters.L, Parameters.K, Parameters.M, Parameters.scale, Parameters.theta]
        ring
  exact sub_pos.mp hgap

private theorem four_product_lt (a b c d A B C D : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h1 : a < A) (h2 : b < B) (h3 : c < C) (h4 : d < D) :
    a * b * c * d < A * B * C * D := by
  have hA : 0 < A := lt_trans ha h1
  have hC : 0 < C := lt_trans hc h3
  have hAB : a * b < A * B := lt_trans
    (mul_lt_mul_of_pos_right h1 hb) (mul_lt_mul_of_pos_left h2 hA)
  have hCD : c * d < C * D := lt_trans
    (mul_lt_mul_of_pos_right h3 hd) (mul_lt_mul_of_pos_left h4 hC)
  have hABpos : 0 < A * B := mul_pos hA (lt_trans hb h2)
  have hprod := lt_trans (mul_lt_mul_of_pos_right hAB (mul_pos hc hd))
    (mul_lt_mul_of_pos_left hCD hABpos)
  simpa only [mul_assoc] using hprod

private theorem four_product_le (a b c d A B C D : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h1 : a ≤ A) (h2 : b ≤ B) (h3 : c ≤ C) (h4 : d ≤ D) :
    a * b * c * d ≤ A * B * C * D := by
  have hA : 0 ≤ A := le_trans ha h1
  have hC : 0 ≤ C := le_trans hc h3
  have hAB : a * b ≤ A * B := le_trans
    (mul_le_mul_of_nonneg_right h1 hb) (mul_le_mul_of_nonneg_left h2 hA)
  have hCD : c * d ≤ C * D := le_trans
    (mul_le_mul_of_nonneg_right h3 hd) (mul_le_mul_of_nonneg_left h4 hC)
  have hABpos : 0 ≤ A * B := mul_nonneg hA (le_trans hb h2)
  have hprod := le_trans (mul_le_mul_of_nonneg_right hAB (mul_nonneg hc hd))
    (mul_le_mul_of_nonneg_left hCD hABpos)
  simpa only [mul_assoc] using hprod

/-- The undivided strict comparisons contradict the non-strict product
forced by positive saturated masses. This is used only after deriving the
comparisons and all signs from resident equations. -/
theorem strict_product_exclusion (p : Parameters) (hp : Positive p) (htheta : 0 < p.theta)
    (GA UA EB GB GC VC GD ID : ℝ)
    (_hGA : 0 < GA) (hUA : 0 < UA) (hEB : 0 < EB) (_hGB : 0 < GB)
    (_hGC : 0 < GC) (hVC : 0 < VC) (_hGD : 0 < GD) (hID : 0 < ID)
    (h1 : p.Q * EB < p.P * p.f * p.i * GA)
    (h2 : p.L * VC < p.j * p.theta * GD)
    (h3 : p.P * UA < p.a * p.k * GC)
    (h4 : p.a * p.M * ID < p.Q * GB)
    (hsat : GA * GD * GC * GB ≤ EB * VC * UA * ID) : False := by
  have hconstant := comparison_constant p hp
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl,hu,hv⟩
  have hP : 0 < p.P := by unfold Parameters.P; positivity
  have hQ : 0 < p.Q := by unfold Parameters.Q; positivity
  have hL : 0 < p.L := by unfold Parameters.L Parameters.K; positivity
  have hM : 0 < p.M := by unfold Parameters.M; positivity
  have hscale : 0 < p.scale := by unfold Parameters.scale; positivity
  have hmult := four_product_lt
    (p.Q * EB) (p.L * VC) (p.P * UA) (p.a * p.M * ID)
    (p.P * p.f * p.i * GA) (p.j * p.theta * GD)
    (p.a * p.k * GC) (p.Q * GB)
    (by positivity) (by positivity) (by positivity) (by positivity) h1 h2 h3 h4
  have hnormalized : (p.Q * p.P * p.a) *
      ((p.L * p.M) * (EB * VC * UA * ID)) <
      (p.Q * p.P * p.a) * (p.scale * (GA * GD * GC * GB)) := by
    convert hmult using 1 <;> (try dsimp [Parameters.scale]) <;> ring
  have hcommon : 0 < p.Q * p.P * p.a := by positivity
  have hscaledGap : 0 < (p.Q * p.P * p.a) *
      (p.scale * (GA * GD * GC * GB) - (p.L * p.M) * (EB * VC * UA * ID)) := by
    nlinarith only [hnormalized]
  have hstrict := sub_pos.mp ((mul_pos_iff_of_pos_left hcommon).mp hscaledGap)
  have hconstantScaled := mul_lt_mul_of_pos_right hconstant
    (show 0 < EB * VC * UA * ID by positivity)
  have hsaturated := mul_le_mul_of_nonneg_left hsat (le_of_lt hscale)
  linarith only [hstrict, hconstantScaled, hsaturated]

/-- A normalized actual source block. Zero weights mean an unselected
source; positive weight on15 requires its actual resident to be positive. -/
structure SourceBlock (p : Parameters) where
  w7 : ℝ
  w15 : ℝ
  w23 : ℝ
  s15 : ℝ
  v23 : ℝ
  F : ℝ
  A3 : ℝ
  A4 : ℝ
  G3 : ℝ
  w7_nonneg : 0 ≤ w7
  w15_nonneg : 0 ≤ w15
  w23_nonneg : 0 ≤ w23
  normalized : w7 + w15 + w23 = 1
  v23_nonneg : 0 ≤ v23
  physical15 : 0 < w15 → 0 < s15
  face7_growth : F = 1 + p.h * (p.f - p.g) - p.i
  face15_resident : (1 + p.f * p.h) * s15 = F
  population3 : A3 = w15 * s15
  population4 : A4 = w23 * v23
  growth3 : G3 = w7 * F + w23 * (F + p.i * v23)

/-- Explicit actual-population equations sufficient for the profile A
exclusion. The four groups are source A, fixed27 B, terminal C, and fixed57 D.
No strict growth comparison or missing-species growth sign is a field. -/
structure ResidentData (p : Parameters) where
  source : SourceBlock p
  GA : ℝ
  UA : ℝ
  EB : ℝ
  GB : ℝ
  GC : ℝ
  VC : ℝ
  GD : ℝ
  ID : ℝ
  G0 : ℝ
  middleShift : ℝ
  middle_resident : p.Q * middleShift = p.a * p.e + p.a * p.v + p.c + p.u
  middle_rate : GB = 1 + p.k * middleShift +
    p.l * (p.h + p.i * p.j * middleShift)
  last_rate : (1 + p.b * p.j + p.c * p.M) * GD =
    p.N + p.a * (p.f * p.i * p.j + p.g * p.M)
  sourceX : ℝ
  sourceT : ℝ
  sourceV : ℝ
  sourceR : ℝ
  sourceX_pos : 0 < sourceX
  source_row0 : p.P * sourceT = (p.a * p.e + p.u) * sourceX + p.b * sourceV
  source_row4 : GA = p.j * sourceT + sourceV
  source_row2 : EB = p.f * sourceR - sourceX
  source_row3 : source.G3 = p.h * sourceX + sourceR - p.i * sourceV
  crossT : ℝ
  crossX : ℝ
  crossR : ℝ
  crossY : ℝ
  crossZ : ℝ
  terminalC3 : ℝ
  crossZ_pos : 0 < crossZ
  terminalC3_pos : 0 < terminalC3
  crossR_actual : crossR = terminalC3 - source.A3
  cross_row2 : crossX = -p.f * crossR + p.g * crossZ
  cross_row3 : crossR = p.h * crossX - p.i * source.A4 + source.G3
  cross_row0 : G0 = crossT - p.a * crossY + p.b * source.A4 + p.c * crossZ + p.u * crossX
  cross_row1 : GC = p.d * crossT + crossY + p.e * crossX + p.v * crossZ
  cross_row5 : UA = p.k * crossT - p.l * crossR - crossZ
  terminalT : ℝ
  terminalX : ℝ
  terminalW : ℝ
  terminalY : ℝ
  terminalX_pos : 0 < terminalX
  terminalW_pos : 0 < terminalW
  terminalY_nonneg : 0 ≤ terminalY
  terminal_row0 : p.K * terminalT = p.a * terminalY +
    (p.b + p.c * p.l * p.i) * terminalW - p.theta * terminalX - G0
  terminal_row4 : VC = -p.j * terminalT - terminalW
  terminal_row2 : GD = p.H * terminalX -
    p.i * (p.f + p.g * p.l) * terminalW + p.g * p.k * terminalT
  fixedT : ℝ
  fixedZ : ℝ
  fixedBeta : ℝ
  fixedZ_pos : 0 < fixedZ
  fixedBeta_pos : 0 < fixedBeta
  fixed_row5 : GB = p.M * fixedT + fixedZ
  fixed_row1 : ID = p.d * fixedT - fixedBeta - p.v * fixedZ
  fixed_row0 : p.c * fixedZ = p.a * fixedBeta + (1 + p.b * p.j) * fixedT

/-- All six componentwise nonpositive mean growth inequalities, with
strictly positive group masses. -/
structure Saturated {p : Parameters} (v : ResidentData p) where
  alpha : ℝ
  beta : ℝ
  gamma : ℝ
  eta : ℝ
  alpha_pos : 0 < alpha
  beta_pos : 0 < beta
  gamma_pos : 0 < gamma
  eta_pos : 0 < eta
  row0 : gamma * v.G0 ≤ 0
  row1 : gamma * v.GC ≤ eta * v.ID
  row2 : eta * v.GD ≤ beta * v.EB
  row3 : alpha * v.source.G3 ≤ 0
  row4 : alpha * v.GA ≤ gamma * v.VC
  row5 : beta * v.GB ≤ alpha * v.UA

/-- The complete local exclusion from the displayed actual resident
equations and positive populations. All eight growth signs, source
separation, four strict comparisons, and the weight contradiction are
derived inside the proof. -/
theorem exclusion (p : Parameters) (hp : Positive p)
    (v : ResidentData p) (s : Saturated v) : False := by
  have hpFull := hp
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl,hu,hv⟩
  have hP : 0 < p.P := by unfold Parameters.P; positivity
  have hQ : 0 < p.Q := by unfold Parameters.Q; positivity
  have hM : 0 < p.M := by unfold Parameters.M; positivity
  have hN : 0 < p.N := by unfold Parameters.N Parameters.H; positivity
  have hmiddle : 0 < v.middleShift := (mul_pos_iff_of_pos_left hQ).mp
    (v.middle_resident ▸ (by positivity))
  have hGB : 0 < v.GB := by rw [v.middle_rate]; positivity
  have hden : 0 < 1 + p.b * p.j + p.c * p.M := by positivity
  have hGD : 0 < v.GD := (mul_pos_iff_of_pos_left hden).mp
    (v.last_rate ▸ (by positivity))
  have hUA : 0 < v.UA := (mul_pos_iff_of_pos_left s.alpha_pos).mp
    (lt_of_lt_of_le (mul_pos s.beta_pos hGB) s.row5)
  have hEB : 0 < v.EB := (mul_pos_iff_of_pos_left s.beta_pos).mp
    (lt_of_lt_of_le (mul_pos s.eta_pos hGD) s.row2)
  have hG0 : v.G0 ≤ 0 := by
    by_contra hn
    have hp0 : 0 < s.gamma * v.G0 := mul_pos s.gamma_pos (lt_of_not_ge hn)
    linarith only [hp0, s.row0]
  have hG3 : v.source.G3 ≤ 0 := by
    by_contra hn
    have hp3 : 0 < s.alpha * v.source.G3 := mul_pos s.alpha_pos (lt_of_not_ge hn)
    linarith only [hp3, s.row3]
  obtain ⟨hGA, hfirst⟩ := source_comparison
    p.a p.b p.d p.e p.f p.h p.i p.j p.u v.sourceX v.sourceT v.sourceV v.sourceR
    v.GA v.EB v.source.G3 ha hb hd he hf hh hi hj hu v.sourceX_pos hEB hG3
    v.source_row0 v.source_row4 v.source_row2 v.source_row3
  have hVC : 0 < v.VC := (mul_pos_iff_of_pos_left s.gamma_pos).mp
    (lt_of_lt_of_le (mul_pos s.alpha_pos hGA) s.row4)
  have hshape := source_separation p.f p.h p.i
    v.source.w7 v.source.w15 v.source.w23 v.source.s15 v.source.v23
    v.source.F v.source.A3 v.source.A4 v.source.G3 hf hh hi
    v.source.w7_nonneg v.source.w15_nonneg v.source.w23_nonneg v.source.v23_nonneg
    v.source.physical15 v.source.face15_resident v.source.population3
    v.source.population4 v.source.growth3 hG3
  have hA4 : 0 ≤ v.source.A4 := by
    rw [v.source.population4]
    exact mul_nonneg v.source.w23_nonneg v.source.v23_nonneg
  obtain ⟨hGC, hthird⟩ := cross_comparison
    p.a p.b p.c p.d p.e p.f p.g p.h p.i p.k p.l p.u p.v
    v.crossT v.crossX v.crossR v.crossZ v.source.A4 v.source.A3 v.terminalC3
    v.crossY v.GC v.UA v.G0 v.source.G3 ha hb hc hd he hf hg hh hi hk hl hu hv
    v.crossZ_pos hA4 v.terminalC3_pos hUA hG0 hG3 hshape v.crossR_actual
    v.cross_row2 v.cross_row3 v.cross_row0 v.cross_row1 v.cross_row5
  have hID : 0 < v.ID := (mul_pos_iff_of_pos_left s.eta_pos).mp
    (lt_of_lt_of_le (mul_pos s.gamma_pos hGC) s.row1)
  have hsecond := terminal_comparison p hpFull
    v.terminalT v.terminalX v.terminalW v.terminalY v.G0 v.GD v.VC
    v.terminalW_pos v.terminalY_nonneg hG0 v.terminal_row0 v.terminal_row4 v.terminal_row2
  have hL : 0 < p.L := by unfold Parameters.L Parameters.K; positivity
  have htheta : 0 < p.theta := by
    have hpositive : 0 < p.j * p.theta * v.GD :=
      lt_trans (mul_pos hL hVC) hsecond
    have hjtheta : 0 < p.j * p.theta :=
      (mul_pos_iff_of_pos_right hGD).mp hpositive
    exact (mul_pos_iff_of_pos_left hj).mp hjtheta
  have hfourth := fixed_comparison p.a p.b p.d p.j p.k p.i p.l p.c p.v
    v.fixedT v.fixedZ v.fixedBeta v.GB v.ID ha hb hd hj hk hi hl hc hv v.fixedZ_pos
    v.fixed_row5 v.fixed_row1 v.fixed_row0
  have hprod := four_product_le
    (s.alpha * v.GA) (s.eta * v.GD) (s.gamma * v.GC) (s.beta * v.GB)
    (s.gamma * v.VC) (s.beta * v.EB) (s.eta * v.ID) (s.alpha * v.UA)
    (le_of_lt (mul_pos s.alpha_pos hGA)) (le_of_lt (mul_pos s.eta_pos hGD))
    (le_of_lt (mul_pos s.gamma_pos hGC)) (le_of_lt (mul_pos s.beta_pos hGB))
    s.row4 s.row2 s.row1 s.row5
  have hnormalized : (s.alpha * s.beta * s.gamma * s.eta) *
      (v.GA * v.GD * v.GC * v.GB) ≤ (s.alpha * s.beta * s.gamma * s.eta) *
      (v.EB * v.VC * v.UA * v.ID) := by
    convert hprod using 1 <;> ring
  have hmass : 0 < s.alpha * s.beta * s.gamma * s.eta :=
    mul_pos (mul_pos (mul_pos s.alpha_pos s.beta_pos) s.gamma_pos) s.eta_pos
  have hsat : v.GA * v.GD * v.GC * v.GB ≤ v.EB * v.VC * v.UA * v.ID := by
    by_contra hn
    have hpositive := mul_pos hmass (sub_pos.mpr (lt_of_not_ge hn))
    nlinarith only [hnormalized, hpositive]
  exact strict_product_exclusion p hpFull htheta v.GA v.UA v.EB v.GB v.GC v.VC v.GD v.ID
    hGA hUA hEB hGB hGC hVC hGD hID hfirst hsecond hthird hfourth hsat

/-- No positive saturated group weights exist for any physical actual-row
data in the profile A theorem. -/
theorem no_saturated (p : Parameters) (hp : Positive p) (v : ResidentData p) :
    ¬ Nonempty (Saturated v) := by
  rintro ⟨s⟩
  exact exclusion p hp v s

#print axioms source_separation
#print axioms source_comparison
#print axioms cross_comparison
#print axioms terminal_comparison
#print axioms fixed_comparison
#print axioms comparison_constant
#print axioms strict_product_exclusion
#print axioms exclusion
#print axioms no_saturated
end Maths.SixSpeciesClassification.ProfileAUVExclusion
