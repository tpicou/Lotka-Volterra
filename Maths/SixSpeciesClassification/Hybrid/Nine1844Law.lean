import Maths.SixSpeciesClassification.RowOneExtension
import Lean.Util.CollectAxioms

/-! Scalar data for faces 3, 7, 11, 13, 28, 30, 56, 57 and 58.
All interactions are optional. Resident equations hold on the formal
faces, while resident positivity is used only at positive mass. -/
namespace Maths.SixSpeciesClassification.Hybrid.Nine1844
noncomputable section

set_option maxHeartbeats 4000000

structure Data where
  a : ℝ
  b : ℝ
  ell : ℝ
  c : ℝ
  p : ℝ
  q : ℝ
  t : ℝ
  d : ℝ
  f : ℝ
  g : ℝ
  h : ℝ
  i : ℝ
  m : ℝ
  j : ℝ
  k : ℝ
  l : ℝ
  alpha : ℝ
  eta : ℝ
  lam : ℝ
  beta : ℝ
  gamma0 : ℝ
  gamma1 : ℝ
  w0 : ℝ
  w1 : ℝ
  u : ℝ
  r : ℝ
  u1 : ℝ
  r1 : ℝ
  sigma : ℝ
  x : ℝ
  y : ℝ
  X : ℝ
  Y : ℝ
  x4 : ℝ
  z : ℝ
  w : ℝ
  v : ℝ
  w2 : ℝ
  T : ℝ
  z2 : ℝ
  w2pop : ℝ
  v2 : ℝ

namespace Data
variable (s : Data)

def gamma := s.gamma0 + s.gamma1
def omega := s.w0 + s.w1
def W := s.omega + s.w2
def U := s.omega + (1 - s.T) * s.w2
def P := s.z * s.omega + s.z2 * s.w2
def I2 := 1 + s.c * (1 - s.T) + s.p * s.z2 + s.q * (s.w2pop - 1) + s.t * (s.v2 - 1)
def M2 := s.f * s.z2 - 1 - s.d * (1 - s.T)
def theta := 1 - s.u
def theta1 := 1 - s.u1
def D0 := 1 + s.a * s.c
def Q := s.g + s.h * s.d
def L := 1 + s.h * s.f
def D2 := s.L + s.i * s.j
def B3 := 1 + s.k * s.l
def R := 1 + s.c - s.q - s.t
def C := s.j - s.k - 1
def D := s.l - 1
def A := 1 + s.f + s.d * s.theta
def Bv := s.h - s.i - s.m - 1 - s.g * s.theta
def E := s.h * s.A - s.Bv
def A1 := 1 + s.f * s.sigma + s.d * s.theta1
def C1 := s.j * s.sigma - s.k - 1
def F := s.c * s.x - s.R - s.p * s.X
def G := 1 + s.k + s.j * s.X
def H := s.a + s.ell - 1 - s.b * s.Y
def I := s.R + s.p * s.Y + s.q * s.x4
def J := 1 + s.k * s.l + s.l * s.j * s.Y
def M := s.f * s.z - (1 + s.d)
def K := 1 - s.a + s.b * s.z + s.ell * (s.v - 1)
def IT := 1 + s.c + s.p * s.z + s.q * (s.w - 1) + s.t * (s.v - 1)
def Z := s.X - s.Y

end Data

structure Law (s : Data) : Prop where
  a0 : 0 ≤ s.a
  b0 : 0 ≤ s.b
  ell0 : 0 ≤ s.ell
  c0 : 0 ≤ s.c
  p0 : 0 ≤ s.p
  q0 : 0 ≤ s.q
  t0 : 0 ≤ s.t
  d0 : 0 ≤ s.d
  f0 : 0 ≤ s.f
  g0 : 0 ≤ s.g
  h0 : 0 ≤ s.h
  i0 : 0 ≤ s.i
  m0 : 0 ≤ s.m
  j0 : 0 ≤ s.j
  k0 : 0 ≤ s.k
  l0 : 0 ≤ s.l
  alpha0 : 0 ≤ s.alpha
  eta0 : 0 ≤ s.eta
  lam0 : 0 ≤ s.lam
  beta0 : 0 ≤ s.beta
  gamma00 : 0 ≤ s.gamma0
  gamma10 : 0 ≤ s.gamma1
  w00 : 0 ≤ s.w0
  w10 : 0 ≤ s.w1
  w20 : 0 ≤ s.w2
  mass : 0 < s.alpha + s.eta + s.lam + s.beta + s.gamma + s.w0 + s.w1 + s.w2
  face3 : 0 < s.alpha → 0 < s.u ∧ 0 < s.r
  face11 : 0 < s.lam → 0 < s.u1 ∧ 0 < s.r1 ∧ 0 < 1 - s.sigma
  face13 : 0 < s.beta → 0 < s.x ∧ 0 < s.y
  face28 : 0 < s.gamma → 0 < 1 + s.Y ∧ 0 < s.x4
  face57 : 0 < s.w2 → 0 < s.T
  eqU : s.u = 1 + s.a * (s.r - 1) - s.b - s.ell
  eqR : s.r = s.R - s.p - s.c * s.u
  eqU1 : s.u1 = 1 + s.a * (s.r1 - 1) - s.b * s.sigma - s.ell
  eqR1 : s.r1 = s.R - s.p * s.sigma - s.c * s.u1
  eqSigma : s.h - s.i - s.m = s.g * s.theta1 + s.sigma
  eqX0 : s.x = 1 - s.a - s.ell + s.b * s.X
  eqY2 : s.y = 1 + s.d - s.d * s.x - s.f * s.X
  eqX : s.L * s.X = s.Q * (1 - s.x) + s.i + s.m
  eqY : s.D2 * s.Y = s.Q + s.m - s.i * s.k
  eqW : s.B3 * (s.w - 1) = s.j * s.z
  eqV : s.v - 1 = s.l * (s.w - 1)
  eqZ : s.z = s.g - s.h - s.i * (s.w - 1) - s.m * (s.v - 1)
  eqT : s.T = 1 - s.a + s.b * s.z2 + s.ell * (s.v2 - 1)
  eqW2 : s.B3 * (s.w2pop - 1) = s.j * s.z2
  eqV2 : s.v2 - 1 = s.l * (s.w2pop - 1)
  eqZ2 : s.z2 = s.g * (1 - s.T) - s.h - s.i * (s.w2pop - 1) - s.m * (s.v2 - 1)
  row0 : s.K * s.omega + s.a * s.IT * s.w1 + (s.a * s.I - s.H) * s.gamma1 ≤ s.H * s.gamma0
  row1 : s.I * s.gamma0 + s.IT * s.w0 + s.I2 * s.w2 ≤ s.F * s.beta
  row2 : s.A * s.alpha + s.A1 * s.lam ≤ s.M * s.omega + s.M2 * s.w2
  row3 : s.E * s.eta ≤ s.Bv * s.alpha
  row4 : s.G * s.beta ≤ s.C * (s.alpha + s.eta) + s.C1 * s.lam
  row5 : s.J * s.gamma ≤ s.D * (s.alpha + s.eta + s.lam + s.beta)

namespace Law
variable {s : Data} (r : Law s)
include r

theorem omega0 : 0 ≤ s.omega := add_nonneg r.w00 r.w10

theorem gamma0 : 0 ≤ s.gamma := add_nonneg r.gamma00 r.gamma10

theorem W0 : 0 ≤ s.W := add_nonneg r.omega0 r.w20

theorem D0pos : 0 < s.D0 :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg r.a0 r.c0)

theorem Q0 : 0 ≤ s.Q := add_nonneg r.g0 (mul_nonneg r.h0 r.d0)

theorem Lpos : 0 < s.L :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg r.h0 r.f0)

theorem D2pos : 0 < s.D2 :=
  add_pos_of_pos_of_nonneg r.Lpos (mul_nonneg r.i0 r.j0)

theorem B3pos : 0 < s.B3 :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg r.k0 r.l0)

theorem theta0 : 0 ≤ s.theta := by
  have h : s.D0 * s.theta = s.b + s.ell + s.a * (s.t + s.p + s.q) := by
    have hr := congrArg (fun z : ℝ => s.a * z) r.eqR
    unfold Data.D0 Data.theta
    simp only [Data.R] at hr
    linarith only [r.eqU, hr]
  apply nonneg_of_mul_nonneg_right _ r.D0pos
  rw [h]
  exact add_nonneg (add_nonneg r.b0 r.ell0)
    (mul_nonneg r.a0 (add_nonneg (add_nonneg r.t0 r.p0) r.q0))

theorem theta1_formula :
    s.D0 * s.theta1 = (s.b + s.a * s.p) * s.sigma + s.ell + s.a * (s.t + s.q) := by
  have hr := congrArg (fun z : ℝ => s.a * z) r.eqR1
  unfold Data.D0 Data.theta1
  simp only [Data.R] at hr
  linarith only [r.eqU1, hr]

theorem Apos : 0 < s.A :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one r.f0)
    (mul_nonneg r.d0 r.theta0)

omit r in
theorem Eeq : s.E = s.L + s.i + s.m + s.Q * s.theta := by
  unfold Data.E Data.A Data.Bv Data.Q Data.L
  ring

theorem Epos : 0 < s.E := by
  rw [Eeq]
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg r.Lpos r.i0) r.m0)
    (mul_nonneg r.Q0 r.theta0)

theorem X0 : 0 ≤ s.X := by
  have h : (s.L + s.b * s.Q) * s.X = s.Q * (s.a + s.ell) + s.i + s.m := by
    linarith only [r.eqX, congrArg (fun z : ℝ => s.Q * z) r.eqX0]
  apply nonneg_of_mul_nonneg_right _
    (add_pos_of_pos_of_nonneg r.Lpos (mul_nonneg r.b0 r.Q0))
  rw [h]
  exact add_nonneg (add_nonneg (mul_nonneg r.Q0 (add_nonneg r.a0 r.ell0)) r.i0) r.m0

theorem Gpos : 0 < s.G :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one r.k0) (mul_nonneg r.j0 r.X0)

theorem Jeq :
    s.D2 * s.J = s.B3 * s.L + s.i * s.j + s.l * s.j * (s.Q + s.m) := by
  have h := congrArg (fun z : ℝ => s.l * s.j * z) r.eqY
  unfold Data.J Data.B3 Data.D2
  simp only [Data.D2] at h
  linarith only [h]

theorem Jpos : 0 < s.J := by
  apply pos_of_mul_pos_right _ r.D2pos.le
  rw [r.Jeq]
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (mul_pos r.B3pos r.Lpos) (mul_nonneg r.i0 r.j0))
    (mul_nonneg (mul_nonneg r.l0 r.j0) (add_nonneg r.Q0 r.m0))

end Law

open Lean Elab Command in
run_cmd do
  for decl in #[``Law.omega0, ``Law.gamma0, ``Law.W0, ``Law.D0pos, ``Law.Q0, ``Law.Lpos, ``Law.D2pos,
      ``Law.B3pos, ``Law.theta0, ``Law.theta1_formula, ``Law.Apos, ``Law.Eeq, ``Law.Epos,
      ``Law.X0, ``Law.Gpos, ``Law.Jeq, ``Law.Jpos] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Nine1844
