import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! The common eight-face law for the two outputs of species 4.
Coordinates are deficits 1 minus the population divided by the positive
equilibrium. A is 6,22,38 and its part L is 6,22. N is the union of B=37,
C=44 and D=48,49,52. The part P of D is 48,49. Every uppercase coordinate
is an unnormalized sum, so zero weights cause no division. -/
namespace Maths.SixSpeciesClassification.Hybrid.DualEight
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

structure Params where
  u : ℝ
  d : ℝ
  R : ℝ
  e : ℝ
  f : ℝ
  r : ℝ
  a : ℝ
  b : ℝ
  i : ℝ
  L : ℝ
  k : ℝ
  l : ℝ
  m : ℝ
  h : ℝ
  n : ℝ
  s : ℝ
  p : ℝ
  u0 : 0 ≤ u
  d0 : 0 ≤ d
  R0 : 0 ≤ R
  e0 : 0 ≤ e
  f0 : 0 ≤ f
  r0 : 0 ≤ r
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  i0 : 0 ≤ i
  L0 : 0 ≤ L
  k0 : 0 ≤ k
  l0 : 0 ≤ l
  m0 : 0 ≤ m
  h0 : 0 ≤ h
  n0 : 0 ≤ n
  s0 : 0 ≤ s
  p0 : 0 ≤ p
  hr : h = 0 ∨ r = 0

def Params.nA (p : Params) := p.n+p.h*p.f
def Params.c (p : Params) := 1+p.b*p.f

structure Data (p : Params) where
  w6 : ℝ
  w22 : ℝ
  w38 : ℝ
  wB : ℝ
  wC : ℝ
  wP : ℝ
  w52 : ℝ
  XL : ℝ
  XM : ℝ
  VM : ℝ
  XB : ℝ
  VB : ℝ
  JB : ℝ
  xC : ℝ
  vC : ℝ
  JP : ℝ
  VP : ℝ
  XD : ℝ
  VD : ℝ

variable {p : Params}

namespace Data
variable (q : Data p)
def wL := q.w6+q.w22
def wA := q.wL+q.w38
def wD := q.wP+q.w52
def wN := q.wB+q.wC+q.wD
def HL := q.w6-p.m*q.w22
def HA := q.HL+q.w38
def XA := q.XL+q.XM
def VA := q.wL+q.VM
def JD := q.JP+q.w52
def XC := q.wC*q.xC
def VC := q.wC*q.vC
def XN := q.XB+q.XC+q.XD
def TN := q.wB+q.wD+p.l*q.VC
def HN := q.wB+q.wC-p.m*q.VD
def VN := q.VB+q.VC+q.VD
def J := q.wA+q.JB+q.wC+q.JD
def Y := p.f*q.XA+p.r*q.wA+q.wN
def X := q.XA+q.XN
def T := q.wA+q.TN
def H := q.HA+q.HN
def V := q.VA+q.VN
end Data

structure Law (q : Data p) : Prop where
  w6n : 0 ≤ q.w6
  w22n : 0 ≤ q.w22
  w38n : 0 ≤ q.w38
  wBn : 0 ≤ q.wB
  wCn : 0 ≤ q.wC
  wPn : 0 ≤ q.wP
  w52n : 0 ≤ q.w52
  mass : 0 < q.wA+q.wN
  emptyA : q.wA = 0 → q.XA = 0 ∧ q.VA = 0
  emptyB : q.wB = 0 → q.VB = 0
  emptyP : q.wP = 0 → q.JP = 0
  boundB : q.JB ≤ q.wB
  boundP : q.JP ≤ q.wP
  l2 : p.c*q.XL = (p.a-p.b*p.r-p.i-p.k)*q.wL+p.L*q.HL
  l5 : (1+p.s)*q.wL ≤ p.nA*q.XL+p.p*q.HL
  m2 : p.c*q.XM = (p.a-p.b*p.r-p.i+p.L)*q.w38-p.k*q.VM
  a5 : q.VA ≤ p.nA*q.XA-p.s*q.wA+p.p*q.HA
  b0 : q.JB = (p.R-p.d)*q.wB - p.u*q.XB - p.e*q.VB
  b2 : q.XB = p.a*q.JB + (p.L-p.b-p.i)*q.wB - p.k*q.VB
  b5 : q.VB = p.n*q.XB+(p.h+p.p-p.s)*q.wB
  c2 : q.xC = p.a-p.b+p.L-(p.k+p.i*p.l)*q.vC
  c5 : (1+p.s*p.l)*q.vC = p.n*q.xC+p.h+p.p
  d2 : (p.b+p.i)*q.wD+q.XD+(p.k+p.L*p.m)*q.VD ≤ p.a*q.JD
  d5 : (1+p.p*p.m)*q.VD = p.n*q.XD+(p.h-p.s)*q.wD
  p2 : (p.b+p.i+1)*q.wP+(p.k+p.L*p.m)*q.VP ≤ p.a*q.JP
  p5 : (1+p.p*p.m)*q.VP = (p.n+p.h-p.s)*q.wP
  g0 : q.J+p.u*q.X+p.d*q.T-p.R*q.H+p.e*q.V ≤ 0
  g1 : q.Y-p.f*q.X-p.r*q.T ≤ 0
  g2 : -p.a*q.J+p.b*q.Y+q.X+p.i*q.T-p.L*q.H+p.k*q.V ≤ 0
  g3 : q.T-p.l*q.V ≤ 0
  g4 : q.H+p.m*q.V ≤ 0
  g5 : q.V-p.h*q.Y-p.n*q.X+p.s*q.T-p.p*q.H ≤ 0

variable {q : Data p}

theorem Params.c_pos (p : Params) : 0 < p.c :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg p.b0 p.f0)

theorem Params.nA_nonneg (p : Params) : 0 ≤ p.nA :=
  add_nonneg p.n0 (mul_nonneg p.h0 p.f0)

theorem Law.wLn (r : Law q) : 0 ≤ q.wL := add_nonneg r.w6n r.w22n

theorem Law.wAn (r : Law q) : 0 ≤ q.wA := add_nonneg r.wLn r.w38n

theorem Law.wDn (r : Law q) : 0 ≤ q.wD := add_nonneg r.wPn r.w52n

theorem Law.wNn (r : Law q) : 0 ≤ q.wN := add_nonneg (add_nonneg r.wBn r.wCn) r.wDn

theorem Law.mask4_A (r : Law q) : q.HA ≤ q.wA := by
  unfold Data.HA Data.HL Data.wA Data.wL
  linarith only [mul_nonneg p.m0 r.w22n,r.w22n]

theorem Law.mask0_D (r : Law q) : q.JD ≤ q.wD := by
  unfold Data.JD Data.wD
  linarith only [r.boundP]

theorem Law.n1 (r : Law q) : q.wN ≤ p.f*q.XN+p.r*q.TN := by
  have h := r.g1
  unfold Data.Y Data.X Data.T at h
  linarith only [h]

theorem Law.n2 (r : Law q) :
    -p.a*(q.J-q.wA)+p.b*q.wN+q.XN+p.i*q.TN-p.L*q.HN+p.k*q.VN ≤ 0 := by
  have e := congrArg (fun t => q.wC*t) r.c2
  unfold Data.J Data.wN Data.XN Data.TN Data.HN Data.VN Data.VC Data.XC
  linarith only [r.b2,e,r.d2]

theorem Law.n5 (r : Law q) :
    q.VN = p.h*q.wN+p.n*q.XN-p.s*q.TN+p.p*q.HN := by
  have e := congrArg (fun t => q.wC*t) r.c5
  unfold Data.wN Data.XN Data.TN Data.HN Data.VN Data.VC Data.XC
  linarith only [r.b5,e,r.d5]

open Lean Elab Command in
run_cmd do
  for decl in #[``Params.c_pos, ``Params.nA_nonneg, ``Law.wLn, ``Law.wAn, ``Law.wDn, ``Law.wNn, ``Law.mask4_A, ``Law.mask0_D, ``Law.n1, ``Law.n2, ``Law.n5] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.DualEight
