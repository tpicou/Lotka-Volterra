import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

/-! The eleven-face scalar problem for the optional point 1896.
The lower masks 24,25,28,29,56,57,60 have residents 3 and 4, and
lack species 1. Their total weight is α. The aggregate deviations
T and U5 sum population 3 minus one and one minus population 5,
respectively, with the same weights. S0 and S2 are population sums.
Masks 37 and 38 have weights β,γ. Masks 42 and 43 together have
weight δ. A43 is the weighted population 0 on mask 43.
All sixteen off-diagonal magnitudes can vanish independently. -/
namespace Maths.SixSpeciesClassification.Hybrid.Eleven1896
noncomputable section
set_option maxHeartbeats 4000000

structure Data where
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
  m : ℝ
  n : ℝ
  o : ℝ
  p : ℝ
  α : ℝ
  β : ℝ
  γ : ℝ
  δ : ℝ
  S0 : ℝ
  S2 : ℝ
  T : ℝ
  U5 : ℝ
  A43 : ℝ
  u : ℝ
  v : ℝ
  z : ℝ
  w : ℝ
  y : ℝ
  X : ℝ
  Z : ℝ

namespace Data
variable (q : Data)

def R := q.i*q.e + q.k
def τ := q.α - q.S2
def U := 1 + q.a*(1-q.w) - q.b - q.c - q.d*q.y
def A := 1 + q.a - q.c + q.b*q.X - q.d*q.Z
def B := 1 - q.f - q.g - q.h*q.Z
def H := 1 + q.i + q.j - q.k*q.z
def K := 1 + q.j - q.R*q.y
def P := 1 + q.a*q.f
def W := q.h + q.f*q.d
def L := q.P*q.τ + q.W*q.U5 + (q.g*q.l + q.f*q.b + q.f*q.c*q.l)*q.T

end Data

/-- Formal residents are defined even on unused masks. Only the three
strict signs in live37 and live38 require the corresponding weight. -/
structure Law (q : Data) : Prop where
  a0 : 0 ≤ q.a
  b0 : 0 ≤ q.b
  c0 : 0 ≤ q.c
  d0 : 0 ≤ q.d
  e0 : 0 ≤ q.e
  f0 : 0 ≤ q.f
  g0 : 0 ≤ q.g
  h0 : 0 ≤ q.h
  i0 : 0 ≤ q.i
  j0 : 0 ≤ q.j
  k0 : 0 ≤ q.k
  l0 : 0 ≤ q.l
  m0 : 0 ≤ q.m
  n0 : 0 ≤ q.n
  o0 : 0 ≤ q.o
  p0 : 0 ≤ q.p
  α0 : 0 ≤ q.α
  β0 : 0 ≤ q.β
  γ0 : 0 ≤ q.γ
  δ0 : 0 ≤ q.δ
  mass : 0 < q.α + q.β + q.γ + q.δ
  s0 : 0 ≤ q.S0
  s2 : 0 ≤ q.S2
  u5 : q.U5 ≤ q.α
  a43 : 0 ≤ q.A43
  lower : (1+q.j*q.l)*q.T = q.i*q.α+q.k*q.U5
  r37_u : q.u = 1 + q.a*(1-q.v) - q.b - q.c - q.d*q.z
  r37_v : q.v = 1 - q.f + q.f*q.u - q.g - q.h*q.z
  r37_z : q.z = q.m + q.n*(q.v-1) - q.o - q.p
  r38_w : q.w = 1 - q.f - q.g - q.h*q.y
  r38_y : (1+q.m*q.e)*q.y = q.n*(q.w-1) - q.o - q.p
  r42_X : q.X = q.j - q.R*q.Z
  r42_Z : (1+q.m*q.e)*q.Z = -q.n + q.o*q.X - q.p
  live37 : 0 < q.β → 0 < q.v
  live38 : 0 < q.γ → 0 < 1+q.e*q.y ∧ 0 < 1+q.y
  row0 : q.α - q.S0 + q.a*q.τ + q.d*q.U5 + (q.b+q.c*q.l)*q.T +
    q.U*q.γ + q.A*q.δ - q.A43 ≤ 0
  row1 : q.α + (1+q.e*q.z)*q.β ≤ q.e*q.U5
  row2 : q.τ - q.f*(q.α-q.S0) + q.h*q.U5 + q.g*q.l*q.T + q.B*q.δ + q.f*q.A43 ≤ 0
  row3 : q.H*q.β + q.K*q.γ ≤ 0
  row4 : (1+q.l*q.X)*q.δ ≤ (q.l-1)*(q.β+q.γ)
  row5 : q.m*q.α + (q.o+q.p*q.l)*q.T + q.U5 ≤ q.n*q.τ

namespace Law
variable {q : Data} (r : Law q)
include r

theorem R_nonneg : 0 ≤ q.R :=
  add_nonneg (mul_nonneg r.i0 r.e0) r.k0

theorem P_pos : 0 < q.P :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg r.a0 r.f0)

theorem W_nonneg : 0 ≤ q.W :=
  add_nonneg r.h0 (mul_nonneg r.f0 r.d0)

theorem T_nonneg (hu : 0 ≤ q.U5) : 0 ≤ q.T := by
  have hp : 0 < 1 + q.j*q.l := add_pos_of_pos_of_nonneg one_pos (mul_nonneg r.j0 r.l0)
  by_contra h
  have neg := mul_neg_of_pos_of_neg hp (lt_of_not_ge h)
  rw [r.lower] at neg
  exact (not_lt_of_ge (add_nonneg (mul_nonneg r.i0 r.α0) (mul_nonneg r.k0 hu))) neg

theorem y_nonpos : q.y ≤ 0 := by
  have eq : (1+q.m*q.e+q.n*q.h)*q.y = -(q.n*(q.f+q.g)+q.o+q.p) := by
    calc
      _ = (1+q.m*q.e)*q.y + q.n*q.h*q.y := by ring
      _ = _ := by rw [r.r38_y,r.r38_w]; ring
  have hp : 0 < 1+q.m*q.e+q.n*q.h := add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg r.m0 r.e0)) (mul_nonneg r.n0 r.h0)
  have hn := add_nonneg (add_nonneg (mul_nonneg r.n0 (add_nonneg r.f0 r.g0)) r.o0) r.p0
  by_contra h
  have pos := mul_pos hp (lt_of_not_ge h)
  rw [eq] at pos
  exact (not_lt_of_ge (neg_nonpos.mpr hn)) pos

theorem X_nonneg : 0 ≤ q.X := by
  have eq : (1+q.m*q.e+q.R*q.o)*q.X = (1+q.m*q.e)*q.j+q.R*(q.n+q.p) := by
    calc
      _ = (1+q.m*q.e)*(q.j-q.R*q.Z) + q.R*q.o*q.X := by rw [← r.r42_X]; ring
      _ = (1+q.m*q.e)*q.j - q.R*((1+q.m*q.e)*q.Z) + q.R*q.o*q.X := by ring
      _ = _ := by rw [r.r42_Z]; ring
  have hm : 0 < 1+q.m*q.e := add_pos_of_pos_of_nonneg one_pos (mul_nonneg r.m0 r.e0)
  have hp := add_pos_of_pos_of_nonneg hm (mul_nonneg r.R_nonneg r.o0)
  have hn := add_nonneg (mul_nonneg hm.le r.j0) (mul_nonneg r.R_nonneg (add_nonneg r.n0 r.p0))
  by_contra h
  have neg := mul_neg_of_pos_of_neg hp (lt_of_not_ge h)
  rw [eq] at neg
  exact (not_lt_of_ge hn) neg

theorem K_pos : 0 < q.K := by
  unfold Data.K
  exact sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos r.R_nonneg r.y_nonpos)
    (add_pos_of_pos_of_nonneg one_pos r.j0))

/-- Combining rows 2 and 0 eliminates both weighted populations S0 and A43. -/
theorem combined : q.L + q.f*q.U*q.γ + (q.B+q.f*q.A)*q.δ ≤ 0 := by
  calc
    _ = (q.τ - q.f*(q.α-q.S0) + q.h*q.U5 + q.g*q.l*q.T + q.B*q.δ + q.f*q.A43) +
        q.f*(q.α - q.S0 + q.a*q.τ + q.d*q.U5 + (q.b+q.c*q.l)*q.T +
          q.U*q.γ + q.A*q.δ - q.A43) := by unfold Data.L Data.W Data.P; ring
    _ ≤ 0 := add_nonpos r.row2 (mul_nonpos_of_nonneg_of_nonpos r.f0 r.row0)

theorem coefficient38 : q.f*q.U = q.P*(q.v-q.w) + q.W*(q.z-q.y) := by
  have fu : q.f*q.u = q.v-q.w + q.h*(q.z-q.y) := by
    rw [r.r37_v,r.r38_w]
    ring
  calc
    _ = q.f*q.u + q.f*q.a*(q.v-q.w) + q.f*q.d*(q.z-q.y) := by
      unfold Data.U
      rw [r.r37_u]
      ring
    _ = _ := by rw [fu]; unfold Data.P Data.W; ring

theorem coefficient42 : q.B + q.f*q.A =
    q.P*q.v + q.W*(q.z-q.Z) + q.f*q.b*(1+q.X) := by
  calc
    _ = (1-q.f+q.f*q.u-q.g-q.h*q.z) + q.a*q.f*q.v +
        (q.h+q.f*q.d)*(q.z-q.Z) + q.f*q.b*(1+q.X) := by
      unfold Data.B Data.A
      rw [r.r37_u]
      ring
    _ = _ := by rw [← r.r37_v]; unfold Data.P Data.W; ring

end Law

open Lean Elab Command in
run_cmd do
  for decl in #[``Law.R_nonneg, ``Law.P_pos, ``Law.W_nonneg, ``Law.T_nonneg, ``Law.y_nonpos, ``Law.X_nonneg, ``Law.K_pos, ``Law.combined, ``Law.coefficient38, ``Law.coefficient42] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Eleven1896
