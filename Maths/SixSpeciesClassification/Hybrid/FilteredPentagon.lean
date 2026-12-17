import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! Gain and loss products for the five common faces at 1706 and 1723.
The scalar hypotheses are written after eliminating resident 2. -/
namespace Maths.SixSpeciesClassification.Hybrid.FilteredPentagon
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

structure Data where
  f : ℝ
  g : ℝ
  u : ℝ
  v : ℝ
  b : ℝ
  c : ℝ
  r : ℝ
  s : ℝ
  k : ℝ
  q : ℝ
  T : ℝ
  y : ℝ
  h : ℝ
  A : ℝ
  z : ℝ
  J : ℝ
  n : ℝ
  X : ℝ
  Y : ℝ
  H : ℝ
  w : ℝ

namespace Data
variable (p : Data)
def C := p.c - p.k*p.q
def E := 1+p.r*(p.g-p.f)-p.s*p.T
def F := -(1+p.C+p.b*p.T)
def B := 1+p.b+p.C*p.h
def D := p.u*p.y+p.v-1
def K := 1+p.f*p.A+p.g
def L := p.r+p.s*p.z-1
def M := p.g*p.Y-1-p.f*p.J
def P := 1-p.u*p.w+p.v*p.H
def N := p.q*p.X-1
def Q := 1-p.q*p.Y
end Data

structure Law (p : Data) : Prop where
  f : 0 ≤ p.f
  g : 0 ≤ p.g
  u : 0 ≤ p.u
  v : 0 ≤ p.v
  b : 0 ≤ p.b
  c : 0 ≤ p.c
  r : 0 ≤ p.r
  s : 0 ≤ p.s
  C : 0 ≤ p.C
  a15 : -1 < p.q
  a54 : -1 < p.X
  a60 : -1 < p.Y
  t15 : p.T = p.u*(p.f-p.g)+p.v
  y39 : (1+p.r*p.g)*p.y = p.f-p.g*p.s
  h39 : (1+p.r*p.g)*p.h = p.r*p.f+p.s
  a29 : p.A = p.b*p.z+p.C
  z29 : p.z = p.u-p.v*p.A
  j60 : p.J = p.k+p.b*p.n-p.c*p.Y
  n60 : p.n = p.u-p.v*p.J
  y60 : -p.Y = p.r+p.s*p.n
  w54 : p.w = -p.f*p.H+p.g*p.X
  x54 : -p.X = p.r*p.w+p.s
  h54 : p.H = p.k+p.b-p.c*p.X
  F : 0 < p.F
  D : 0 < p.D
  M : 0 < p.M
  L : 0 < p.L
  N : 0 < p.N
  Q : 0 < p.Q

namespace Law
variable {p : Data} (l : Law p)
include l

theorem bT : 0 < p.b ∧ p.T < 0 := by
  have h : p.b*p.T < 0 := by
    have f := l.F
    unfold Data.F at f
    linarith only [f,l.C]
  exact ⟨lt_of_le_of_ne l.b (by intro e; rw [← e,zero_mul] at h; exact lt_irrefl _ h),
    lt_of_not_ge fun t => h.not_ge (mul_nonneg l.b t)⟩

theorem fg : p.f < p.g := by
  by_contra! e
  exact l.bT.2.not_ge (l.t15.symm ▸ add_nonneg (mul_nonneg l.u (sub_nonneg.mpr e)) l.v)

theorem rg : 0 < 1+p.r*p.g :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg l.r l.g)

theorem h0 : 0 ≤ p.h := by
  apply nonneg_of_mul_nonneg_right _ l.rg
  rw [l.h39]
  exact add_nonneg (mul_nonneg l.r l.f) l.s

theorem B0 : p.b < p.B := by
  unfold Data.B
  linarith only [mul_nonneg l.C l.h0]

theorem first : p.s*p.F < p.E*p.B := by
  have e : p.s*(-p.T) < p.E := by
    unfold Data.E
    linarith only [mul_nonneg l.r (sub_nonneg.mpr l.fg.le)]
  have e0 := lt_of_le_of_lt (mul_nonneg l.s (neg_nonneg.mpr l.bT.2.le)) e
  have f : p.F < (-p.T)*p.b := by
    unfold Data.F
    linarith only [l.C]
  linarith only [mul_le_mul_of_nonneg_left f.le l.s,mul_lt_mul_of_pos_right e l.bT.1,
    mul_lt_mul_of_pos_left l.B0 e0]

theorem A0 : 0 ≤ p.A := by
  apply nonneg_of_mul_nonneg_right _ (add_pos_of_pos_of_nonneg one_pos (mul_nonneg l.b l.v))
  have a := l.a29
  rw [l.z29] at a
  linarith only [a,l.C,mul_nonneg l.b l.u]

theorem snz : 0 < p.s ∧ p.n < p.z := by
  have v : p.s*p.n < p.s*p.z := by
    have e := l.L
    unfold Data.L at e
    linarith only [e,l.y60,l.a60]
  exact ⟨lt_of_le_of_ne l.s (by intro h; rw [← h,zero_mul,zero_mul] at v;exact lt_irrefl _ v),
    lt_of_mul_lt_mul_left v l.s⟩

theorem JA : p.A < p.J := by
  apply lt_of_mul_lt_mul_left _ l.v
  linarith only [l.snz.2,l.z29,l.n60]

theorem Y0 : 0 < p.Y := by
  have h := l.M
  unfold Data.M at h
  apply lt_of_mul_lt_mul_left _ l.g
  linarith only [h,mul_nonneg l.f (l.A0.trans l.JA.le)]

theorem n0 : p.n < 0 := by
  apply lt_of_mul_lt_mul_left _ l.s
  linarith only [l.y60,l.Y0,l.r]

theorem q0 : 0 < p.q := by
  have h := l.N
  unfold Data.N at h
  by_contra! q
  linarith only [h,mul_nonneg (neg_nonneg.mpr q) (show 0 ≤ 1+p.X by linarith only [l.a54]),l.a15]

theorem YX : p.Y < p.X := by
  have h := l.N
  have g := l.Q
  unfold Data.N at h
  unfold Data.Q at g
  apply lt_of_mul_lt_mul_left _ l.q0.le
  linarith only [h,g]

theorem w0 : p.w < 0 := by
  apply lt_of_mul_lt_mul_left _ l.r
  linarith only [l.x54,l.YX,l.Y0,l.s]

theorem r0 : 0 < p.r := by
  refine lt_of_le_of_ne l.r ?_
  intro e
  have h := l.x54
  rw [← e,zero_mul] at h
  linarith only [h,l.s,l.YX,l.Y0]

theorem fH : 0 < p.f ∧ 0 < p.H := by
  have h : 0 < p.f*p.H := by
    linarith only [l.w54,l.w0,mul_nonneg l.g (l.Y0.trans l.YX).le]
  exact ⟨lt_of_le_of_ne l.f (by intro e; rw [← e,zero_mul] at h; exact lt_irrefl _ h),
    pos_of_mul_pos_right h l.f⟩

theorem second : p.D*p.M < p.f*p.P := by
  have x0 := l.Y0.trans l.YX
  have eq : p.r*p.f*p.H = (1+p.r*p.g)*p.X + p.s := by
    have a := l.x54
    rw [l.w54] at a
    linarith only [a]
  have lo : (1+p.r*p.g)*p.D < p.u*p.f + p.v*(1+p.r*p.g) := by
    unfold Data.D
    linarith only [congrArg (fun z => p.u*z) l.y39,l.rg,mul_nonneg l.u (mul_nonneg l.g l.s)]
  have hi : (p.u*p.f+p.v*(1+p.r*p.g))*p.X < p.r*p.f*p.P := by
    unfold Data.P
    linarith only [mul_pos l.r0 l.fH.1,congrArg (fun z => p.u*p.f*z) l.x54,
      congrArg (fun z => p.v*z) eq,mul_nonneg (mul_nonneg l.u l.f) l.s,mul_nonneg l.v l.s]
  have h : p.M < p.g*p.X := by
    unfold Data.M
    linarith only [mul_nonneg l.f (l.A0.trans l.JA.le),mul_le_mul_of_nonneg_left l.YX.le l.g]
  apply lt_of_mul_lt_mul_left _ l.r
  linarith only [hi,mul_lt_mul_of_pos_right lo x0,mul_pos l.D x0,
    mul_lt_mul_of_pos_left h (mul_pos l.r0 l.D)]

theorem third : p.L*p.N < p.s*p.Q := by
  have e : p.c*p.N = p.q*(p.b-p.H)-p.C := by
    unfold Data.N Data.C
    rw [l.h54]
    ring
  have j : p.c*p.Q = p.q*(p.J-p.b*p.n)+p.C := by
    unfold Data.Q Data.C
    rw [l.j60]
    ring
  have cmp : p.q*(p.J-p.b*p.n) ≤ p.c*p.Q := by linarith only [j,l.C]
  have lt : p.c*p.N < p.q*p.b := by
    linarith only [e,l.C,mul_pos l.q0 l.fH.2]
  have big : p.b*p.L < p.s*(p.J-p.b*p.n) := by
    unfold Data.L
    have z : p.b*p.z < p.J := by linarith only [l.a29,l.C,l.JA]
    linarith only [mul_lt_mul_of_pos_left z l.snz.1,congrArg (fun y => p.b*y) l.y60,
      mul_pos l.bT.1 l.Y0,l.bT.1]
  apply lt_of_mul_lt_mul_left _ l.c
  linarith only [mul_lt_mul_of_pos_left lt l.L,mul_lt_mul_of_pos_left big l.q0,
    mul_le_mul_of_nonneg_left cmp l.s]

theorem product : p.F*p.D*p.N*p.M*p.L < p.E*p.B*p.P*p.Q*p.K := by
  have k : p.f < p.K := by
    unfold Data.K
    linarith only [l.fg,mul_nonneg l.f l.A0]
  have p0 := pos_of_mul_pos_right (lt_trans (mul_pos l.D l.M) l.second) l.f
  have v := mul_lt_mul_of_pos_left k p0
  have h : p.D*p.M < p.P*p.K := by linarith only [v,l.second]
  have a := mul_lt_mul_of_pos_right l.first (mul_pos (mul_pos l.D l.M) (mul_pos l.L l.N))
  have eb := lt_trans (mul_pos l.snz.1 l.F) l.first
  have b := mul_lt_mul_of_pos_left h (mul_pos eb (mul_pos l.L l.N))
  have d := mul_lt_mul_of_pos_left l.third (mul_pos eb (mul_pos p0 (lt_trans l.fH.1 k)))
  apply lt_of_mul_lt_mul_left _ l.s
  linarith only [a,b,d]

end Law

open Lean Elab Command in
run_cmd do
  for decl in #[``Law.bT, ``Law.fg, ``Law.rg, ``Law.h0, ``Law.B0, ``Law.first, ``Law.A0, ``Law.snz, ``Law.JA, ``Law.Y0, ``Law.n0, ``Law.q0, ``Law.YX, ``Law.w0, ``Law.r0, ``Law.fH, ``Law.second, ``Law.third, ``Law.product] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"


end
end Maths.SixSpeciesClassification.Hybrid.FilteredPentagon
