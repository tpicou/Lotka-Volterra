import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

/-! The eight formal faces in coordinates with positive equilibrium one.
x and v denote the deviations of coordinates 2 and 5. P denotes masks
48 and 49 together. The four feasibility bounds are weighted,
so they apply without any fixed choice of occupied faces. -/
namespace Maths.SixSpeciesClassification.Hybrid.EightShared
noncomputable section
set_option maxHeartbeats 4000000

structure Data where
  u : ℝ
  e : ℝ
  d : ℝ
  f : ℝ
  r : ℝ
  j : ℝ
  a : ℝ
  b : ℝ
  i : ℝ
  k : ℝ
  l : ℝ
  g : ℝ
  t : ℝ
  q : ℝ
  m : ℝ
  h : ℝ
  n : ℝ
  s : ℝ
  p : ℝ
  w6 : ℝ
  w22 : ℝ
  w38 : ℝ
  wB : ℝ
  wC : ℝ
  w48 : ℝ
  w49 : ℝ
  w52 : ℝ
  x6 : ℝ
  x38 : ℝ
  xB : ℝ
  xC : ℝ
  x52 : ℝ
  v38 : ℝ
  vB : ℝ
  vC : ℝ
  vP : ℝ
  v52 : ℝ

namespace Data
variable (d : Data)
def wA := d.w6 + d.w22 + d.w38
def wP := d.w48 + d.w49
def wD := d.wP + d.w52
def wN := d.wB + d.wC + d.wD
def XA := (d.w6+d.w22)*d.x6 + d.w38*d.x38
def VA := d.w6+d.w22 + d.w38*d.v38
def HA := d.w6 + d.w22*((d.t + d.q*d.f)*d.x6-d.m) + d.w38
def JD := d.w48 + d.w49*(-d.u-d.e*d.vP-d.d) + d.w52
def XD := d.wP + d.w52*d.x52
def VD := d.wP*d.vP + d.w52*d.v52
def HD := d.t*d.XD + d.q*d.wD - d.m*d.VD
def XN := d.wB*d.xB + d.wC*d.xC + d.XD
def VN := d.wB*d.vB + d.wC*d.vC + d.VD
def TC := d.g + d.l*d.vC
def T := d.wA + d.wB + d.wD + d.wC*d.TC
def X := d.XA + d.XN
def V := d.VA + d.VN
def J := d.wA + d.wB*(-d.u*d.xB-d.e*d.vB-d.d) + d.wC + d.JD
def Y := d.f*d.XA + d.r*d.wA + d.j*d.VA + d.wN
def H := d.HA + d.wB + d.wC + d.HD
end Data

structure Law (d : Data) : Prop where
  u0 : 0 ≤ d.u
  e0 : 0 ≤ d.e
  d0 : 0 ≤ d.d
  f0 : 0 ≤ d.f
  r0 : 0 ≤ d.r
  j0 : 0 ≤ d.j
  a0 : 0 ≤ d.a
  b0 : 0 ≤ d.b
  i0 : 0 ≤ d.i
  k0 : 0 ≤ d.k
  l0 : 0 ≤ d.l
  g0 : 0 ≤ d.g
  t0 : 0 ≤ d.t
  q0 : 0 ≤ d.q
  m0 : 0 ≤ d.m
  h0 : 0 ≤ d.h
  n0 : 0 ≤ d.n
  s0 : 0 ≤ d.s
  p0 : 0 ≤ d.p
  rh : (d.r = 0 ∧ d.j = 0) ∨ (d.h = 0 ∧ d.q = 0)
  js : d.j = 0 ∨ d.s = 0
  ge : d.g = 0 ∨ (d.u = 0 ∧ d.e = 0)
  w60 : 0 ≤ d.w6
  w220 : 0 ≤ d.w22
  w380 : 0 ≤ d.w38
  wB0 : 0 ≤ d.wB
  wC0 : 0 ≤ d.wC
  w480 : 0 ≤ d.w48
  w490 : 0 ≤ d.w49
  w520 : 0 ≤ d.w52
  mass : d.wA + d.wN = 1
  a6 : (1+d.b*d.f)*d.x6 = d.a-d.b*d.r-d.i-(d.k+d.b*d.j)
  a38 : (1+d.b*d.f)*d.x38 = d.a-d.b*d.r-d.i-(d.k+d.b*d.j)*d.v38
  v38 : d.v38 = (d.n+d.h*d.f)*d.x38 + d.p-d.s
  b2 : (1+d.a*d.u)*d.xB = -d.b-d.i-d.a*d.d-(d.k+d.a*d.e)*d.vB
  b5 : d.vB = d.n*d.xB + d.h+d.p-d.s
  c2 : d.xC = d.a-d.b-d.i*d.TC-d.k*d.vC
  c5 : d.vC + d.s*d.TC = d.n*d.xC+d.h+d.p
  d2 : d.x52 = d.a-d.b-d.i-d.k*d.v52
  d5 : (1+d.p*d.m)*d.v52 = (d.n+d.p*d.t)*d.x52 + d.h+d.p*d.q-d.s
  pair : (1+d.p*d.m)*d.vP = d.n+d.p*d.t + d.h+d.p*d.q-d.s
  z0 : d.J+d.u*d.X+d.e*d.V+d.d*d.T ≤ 0
  z1 : d.Y-d.f*d.X-d.r*d.T-d.j*d.V ≤ 0
  z2 : -d.a*d.J+d.b*d.Y+d.X+d.i*d.T+d.k*d.V ≤ 0
  z3 : d.T-d.l*d.V-d.g*d.J ≤ 0
  z4 : d.H-d.t*d.X-d.q*d.Y+d.m*d.V ≤ 0
  z5 : d.V-d.h*d.Y-d.n*d.X+d.s*d.T-d.p*d.H ≤ 0
  sum5 : d.VA-(d.n+d.h*d.f)*d.XA+d.s*d.wA-d.p*d.HA ≤ 0
  sum2 : -d.a*d.JD+(d.b+d.i)*d.wD+d.XD+d.k*d.VD ≤ 0
  pair2 : -d.a*(d.w48+d.w49*(-d.u-d.e*d.vP-d.d))+(d.b+d.i+1+d.k*d.vP)*d.wP ≤ 0
  h22 : d.w22 * ((d.t + d.q*d.f)*d.x6-d.m) ≤ d.w22
  h37 : d.wB * (-d.u*d.xB-d.e*d.vB-d.d) ≤ d.wB
  h44 : d.wC * d.TC ≤ d.wC
  h52 : d.w52 * (d.t*d.x52+d.q-d.m*d.v52) ≤ d.w52

namespace Law
variable {d : Data} (r : Law d)
include r
theorem A0 : 0 ≤ d.wA := by unfold Data.wA; linarith [r.w60,r.w220,r.w380]
theorem P0 : 0 ≤ d.wP := add_nonneg r.w480 r.w490
theorem D0 : 0 ≤ d.wD := add_nonneg r.P0 r.w520
theorem N0 : 0 ≤ d.wN := add_nonneg (add_nonneg r.wB0 r.wC0) r.D0
theorem outside : d.wN ≤ d.f*d.XN + d.r*(d.T-d.wA) + d.j*d.VN := by
  have h := r.z1
  unfold Data.Y Data.X Data.V at h
  linarith
end Law

open Lean Elab Command in
run_cmd do
  for decl in #[``Law.A0, ``Law.P0, ``Law.D0, ``Law.N0, ``Law.outside] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.EightShared
