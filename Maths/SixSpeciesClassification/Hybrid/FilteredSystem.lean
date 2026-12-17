import Maths.SixSpeciesClassification.Hybrid.FilteredFive

/-! Both six-coordinate deficit systems reduce to the same five comparisons.
The four coefficients a,e,h,l are signed here. They are nonpositive
at 1723, the negatives of the corresponding magnitudes in the table. -/
namespace Maths.SixSpeciesClassification.Hybrid.FilteredPentagon
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

structure System where
  a : ℝ
  d : ℝ
  e : ℝ
  h : ℝ
  l : ℝ
  m : ℝ
  f : ℝ
  g : ℝ
  u : ℝ
  v : ℝ
  b : ℝ
  c : ℝ
  r : ℝ
  s : ℝ
  f0 : 0 ≤ f
  g0 : 0 ≤ g
  u0 : 0 ≤ u
  v0 : 0 ≤ v
  b0 : 0 ≤ b
  c0 : 0 ≤ c
  r0 : 0 ≤ r
  s0 : 0 ≤ s
  signs : (0 ≤ a ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ h ∧ 0 ≤ l ∧ m = 0) ∨
    (a ≤ 0 ∧ d = 0 ∧ e ≤ 0 ∧ h ≤ 0 ∧ l ≤ 0 ∧ 0 ≤ m)

namespace System
variable (p : System)
def scale := 1+p.a*p.e
def q := (p.a*p.h-p.d)/p.scale
def G0 (x : Pop) := x 0 + p.a*x 2 - p.d*x 5
def G1 (x : Pop) := x 1 - p.f*x 4 + p.g*x 5
def G2 (x : Pop) := x 2 - p.e*x 0 - p.h*x 5
def G3 (x : Pop) := x 3 - p.u*x 1 - p.v*x 4
def G4 (x : Pop) := x 4 + p.l*x 2 - p.m*x 0 + p.b*x 3 + p.c*x 5
def G5 (x : Pop) := x 5 - p.r*x 1 - p.s*x 3

theorem scale_pos : 0 < p.scale := by
  apply add_pos_of_pos_of_nonneg one_pos
  rcases p.signs with h|h
  · exact mul_nonneg h.1 h.2.2.1
  · exact mul_nonneg_of_nonpos_of_nonpos h.1 h.2.2.1

theorem q_eq : p.scale*p.q = p.a*p.h-p.d := mul_div_cancel₀ _ p.scale_pos.ne'

theorem signs_reduced :
    0 ≤ p.c + p.l*p.h ∧ 0 ≤ p.c + p.l*p.h - (p.l*p.e-p.m)*p.q := by
  have base := mul_nonneg p.scale_pos.le p.c0
  have rel := congrArg (fun t => (p.l*p.e-p.m)*t) p.q_eq
  unfold scale at base rel
  rcases p.signs with ⟨_,d,e,h,l,m⟩|⟨a,d,_,h,l,m⟩
  · have good := mul_nonneg l h
    refine ⟨add_nonneg p.c0 good,?_⟩
    apply nonneg_of_mul_nonneg_right _ p.scale_pos
    unfold scale
    rw [m] at rel ⊢
    linarith only [base,rel,good,mul_nonneg l (mul_nonneg e d)]
  · have good := mul_nonneg_of_nonpos_of_nonpos l h
    refine ⟨add_nonneg p.c0 good,?_⟩
    apply nonneg_of_mul_nonneg_right _ p.scale_pos
    unfold scale
    rw [d] at rel
    linarith only [base,rel,good,mul_nonneg m (mul_nonneg_of_nonpos_of_nonpos a h)]

def reduced : Coeff :=
  ⟨p.f,p.g,p.u,p.v,p.b,p.c+p.l*p.h,p.r,p.s,p.l*p.e-p.m,p.q,
    p.f0,p.g0,p.u0,p.v0,p.b0,p.signs_reduced.1,p.r0,p.s0,p.signs_reduced.2⟩

theorem row0 {x : Pop} (h : p.G2 x = 0) :
    p.scale*p.reduced.R0 x = p.G0 x := by
  change p.scale * (x 0+p.q*x 5) = _
  rw [mul_add,← mul_assoc,p.q_eq]
  unfold G2 at h
  unfold G0 scale
  linarith only [congrArg (fun z => p.a*z) h]

theorem row4 {x : Pop} (h : p.G2 x = 0) : p.reduced.R4 x = p.G4 x := by
  unfold G2 at h
  dsimp only [Coeff.R4,reduced,G4]
  linarith only [congrArg (fun z => p.l*z) h]

end System

structure FiveFaces (p : System) (a b c d e : Pop) : Prop where
  a4 : a 4 = 1
  a5 : a 5 = 1
  b3 : b 3 = 1
  b4 : b 4 = 1
  c0 : c 0 = 1
  c3 : c 3 = 1
  d0 : d 0 = 1
  d1 : d 1 = 1
  e1 : e 1 = 1
  e5 : e 5 = 1
  ra0 : p.G0 a = 0
  ra1 : p.G1 a = 0
  ra2 : p.G2 a = 0
  ra3 : p.G3 a = 0
  rb0 : p.G0 b = 0
  rb1 : p.G1 b = 0
  rb2 : p.G2 b = 0
  rb5 : p.G5 b = 0
  rc1 : p.G1 c = 0
  rc2 : p.G2 c = 0
  rc4 : p.G4 c = 0
  rc5 : p.G5 c = 0
  rd2 : p.G2 d = 0
  rd3 : p.G3 d = 0
  rd4 : p.G4 d = 0
  rd5 : p.G5 d = 0
  re0 : p.G0 e = 0
  re2 : p.G2 e = 0
  re3 : p.G3 e = 0
  re4 : p.G4 e = 0
  fa : a 0 < 1
  fc : c 5 < 1
  fd : d 5 < 1
  lossA : p.G4 a < 0
  lossB : p.G3 b < 0
  lossC : p.G0 c < 0
  lossD : p.G1 d < 0
  lossE : p.G5 e < 0
  gainD : 0 < p.G0 d

namespace FiveFaces
variable {p : System} {a b c d e : Pop} (h : FiveFaces p a b c d e)
include h
theorem reduce : Faces p.reduced a b c d e := by
  refine ⟨h.a4,h.a5,h.b3,h.b4,h.c0,h.c3,h.d0,h.d1,h.e1,h.e5,
    ?_,h.ra1,h.ra3,?_,h.rb1,h.rb5,h.rc1,?_,h.rc5,h.rd3,?_,h.rd5,?_,h.re3,?_,
    h.fa,h.fc,h.fd,?_,h.lossB,?_,h.lossD,h.lossE,?_⟩
  · exact (mul_eq_zero.mp ((p.row0 h.ra2).trans h.ra0)).resolve_left p.scale_pos.ne'
  · exact (mul_eq_zero.mp ((p.row0 h.rb2).trans h.rb0)).resolve_left p.scale_pos.ne'
  · exact (p.row4 h.rc2).trans h.rc4
  · exact (p.row4 h.rd2).trans h.rd4
  · exact (mul_eq_zero.mp ((p.row0 h.re2).trans h.re0)).resolve_left p.scale_pos.ne'
  · exact (p.row4 h.re2).trans h.re4
  · rw [p.row4 h.ra2]
    exact h.lossA
  · apply lt_of_mul_lt_mul_left _ p.scale_pos.le
    rw [mul_zero,p.row0 h.rc2]
    exact h.lossC
  · apply lt_of_mul_lt_mul_left _ p.scale_pos.le
    rw [mul_zero,p.row0 h.rd2]
    exact h.gainD

theorem excludes {u v w y z : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hy : 0 < y) (hz : 0 < z)
    (a5 : 0 < p.G5 a) (b4 : 0 < p.G4 b) (c3 : 0 < p.G3 c) (e1 : 0 < p.G1 e)
    (m5 : u*p.G5 a + z*p.G5 e ≤ 0)
    (m4 : v*p.G4 b + u*p.G4 a ≤ 0)
    (m3 : w*p.G3 c + v*p.G3 b ≤ 0)
    (m0 : y*p.G0 d + w*p.G0 c ≤ 0)
    (m1 : z*p.G1 e + y*p.G1 d ≤ 0) : False := by
  refine h.reduce.excludes hu hv hw hy hz a5 ?_ c3 e1 m5 ?_ m3 ?_ m1
  · rw [p.row4 h.rb2]
    exact b4
  · rw [p.row4 h.rb2,p.row4 h.ra2]
    exact m4
  · apply le_of_mul_le_mul_left _ p.scale_pos
    rw [mul_zero]
    rw [← p.row0 h.rd2,← p.row0 h.rc2] at m0
    linarith only [m0]
end FiveFaces

open Lean Elab Command in
run_cmd do
  for decl in #[``System.scale_pos, ``System.q_eq, ``System.signs_reduced, ``System.row0,
      ``System.row4, ``FiveFaces.reduce, ``FiveFaces.excludes] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.FilteredPentagon
