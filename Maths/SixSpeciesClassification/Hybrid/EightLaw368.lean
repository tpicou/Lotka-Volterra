import Maths.SixSpeciesClassification.Hybrid.EightLaw

/-! One extra nonnegative loss δ in row 0 from coordinate 3.
Only masks 37 and 49 have resident coordinate 0. In both, coordinate
3 is absent, so the corrected weighted deviation is J - δ(wB+w49).
The full mean row 0 contributes an additional δ T. The original row
0 estimate is used only on the branch with wC vC nonnegative. -/
namespace Maths.SixSpeciesClassification.Hybrid.Eight
noncomputable section
set_option maxHeartbeats 4000000

structure Law368 (d : Data) (δ : ℝ) : Prop where
  δ0 : 0 ≤ δ
  u0 : 0 ≤ d.u
  e0 : 0 ≤ d.e
  f0 : 0 ≤ d.f
  a0 : 0 ≤ d.a
  b0 : 0 ≤ d.b
  i0 : 0 ≤ d.i
  k0 : 0 ≤ d.k
  l0 : 0 ≤ d.l
  t0 : 0 ≤ d.t
  m0 : 0 ≤ d.m
  h0 : 0 ≤ d.h
  n0 : 0 ≤ d.n
  s0 : 0 ≤ d.s
  p0 : 0 ≤ d.p
  w60 : 0 ≤ d.w6
  w220 : 0 ≤ d.w22
  w380 : 0 ≤ d.w38
  wB0 : 0 ≤ d.wB
  wC0 : 0 ≤ d.wC
  w480 : 0 ≤ d.w48
  w490 : 0 ≤ d.w49
  w520 : 0 ≤ d.w52
  mass : d.wA + d.wN = 1
  a6 : (1+d.b*d.f)*d.x6 = d.a-d.i-d.k
  a38 : (1+d.b*d.f)*d.x38 = d.a-d.i-d.k*d.v38
  v38 : d.v38 = (d.n+d.h*d.f)*d.x38 + d.p-d.s
  b2_raw : (1+d.a*d.u)*d.xB = -d.b-d.i-(d.k+d.a*d.e)*d.vB-d.a*δ
  b5 : d.vB = d.n*d.xB + d.h+d.p-d.s
  c2 : d.xC = d.a-d.b-(d.k+d.i*d.l)*d.vC
  c5 : (1+d.s*d.l)*d.vC = d.n*d.xC+d.h+d.p
  d2 : d.x52 = d.a-d.b-d.i-d.k*d.v52
  d5 : (1+d.p*d.m)*d.v52 = (d.n+d.p*d.t)*d.x52+d.h-d.s
  pair : (1+d.p*d.m)*d.vP = d.n+d.p*d.t+d.h-d.s
  z0_raw : d.J-δ*(d.wB+d.w49)+d.u*d.X+d.e*d.V+δ*d.T ≤ 0
  z1 : d.Y-d.f*d.X ≤ 0
  z2_raw : -d.a*(d.J-δ*(d.wB+d.w49))+d.b*d.Y+d.X+d.i*d.T+d.k*d.V ≤ 0
  z3 : d.T-d.l*d.V ≤ 0
  z4 : d.H-d.t*d.X+d.m*d.V ≤ 0
  z5 : d.V-d.h*d.Y-d.n*d.X+d.s*d.T-d.p*d.H ≤ 0
  sum5 : d.VA-(d.n+d.h*d.f)*d.XA+d.s*d.wA-d.p*d.HA ≤ 0
  sum2_raw : -d.a*(d.JD-δ*d.w49)+(d.b+d.i)*d.wD+d.XD+d.k*d.VD ≤ 0
  pair2_raw : -d.a*(d.w48+d.w49*(-d.u-d.e*d.vP-δ))+(d.b+d.i+1+d.k*d.vP)*d.wP ≤ 0

namespace Law368
variable {d : Data} {δ : ℝ} (r : Law368 d δ)
include r
theorem A0 : 0 ≤ d.wA := by unfold Data.wA; linarith [r.w60,r.w220,r.w380]
theorem P0 : 0 ≤ d.wP := add_nonneg r.w480 r.w490
theorem D0 : 0 ≤ d.wD := add_nonneg r.P0 r.w520
theorem N0 : 0 ≤ d.wN := add_nonneg (add_nonneg r.wB0 r.wC0) r.D0
theorem outside : d.wN ≤ d.f*d.XN := by
  have h := r.z1
  unfold Data.Y Data.X at h
  linarith

theorem b2 : (1+d.a*d.u)*d.xB ≤ -d.b-d.i-(d.k+d.a*d.e)*d.vB := by
  linarith only [r.b2_raw,mul_nonneg r.a0 r.δ0]

theorem z0 (hc : 0 ≤ d.wC*d.vC) : d.J+d.u*d.X+d.e*d.V ≤ 0 := by
  have ht : 0 ≤ d.T-(d.wB+d.w49) := by
    unfold Data.T Data.wD Data.wP
    linarith only [r.A0,r.w480,r.w520,mul_nonneg r.l0 hc]
  linarith only [r.z0_raw,mul_nonneg r.δ0 ht]

theorem z2 : -d.a*d.J+d.b*d.Y+d.X+d.i*d.T+d.k*d.V ≤ 0 := by
  linarith only [r.z2_raw,mul_nonneg (mul_nonneg r.a0 r.δ0) (add_nonneg r.wB0 r.w490)]

theorem sum2 : -d.a*d.JD+(d.b+d.i)*d.wD+d.XD+d.k*d.VD ≤ 0 := by
  linarith only [r.sum2_raw,mul_nonneg (mul_nonneg r.a0 r.δ0) r.w490]

theorem pair2 :
    -d.a*(d.w48+d.w49*(-d.u-d.e*d.vP))+(d.b+d.i+1+d.k*d.vP)*d.wP ≤ 0 := by
  linarith only [r.pair2_raw,mul_nonneg (mul_nonneg r.a0 r.δ0) r.w490]

/-- Add a times the corrected row 0 to the corrected row 2. This works
even when the contribution from mask 44 has negative sign. -/
theorem combined (ht : 0 < d.T) :
    d.a*(d.u*d.X+d.e*d.V)+d.b*d.Y+d.X+d.i*d.T+d.k*d.V ≤ 0 := by
  linarith only [r.z2_raw,mul_nonpos_of_nonneg_of_nonpos r.a0 r.z0_raw,
    mul_nonneg (mul_nonneg r.a0 r.δ0) ht.le]
end Law368

open Lean Elab Command in
run_cmd do
  for decl in #[``Law368.A0, ``Law368.P0, ``Law368.D0, ``Law368.N0, ``Law368.outside, ``Law368.b2, ``Law368.z0, ``Law368.z2, ``Law368.sum2, ``Law368.pair2, ``Law368.combined] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Eight
