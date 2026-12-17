import Maths.SixSpeciesClassification.Hybrid.FilteredPentagon

/-! A direct use of the product inequality on the five reduced resident faces.
A face can be a formal replacement. Only the three named feasibility
inequalities enter the proof. Row zero has already been scaled. -/
namespace Maths.SixSpeciesClassification.Hybrid.FilteredPentagon
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

structure Coeff where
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
  f0 : 0 ≤ f
  g0 : 0 ≤ g
  u0 : 0 ≤ u
  v0 : 0 ≤ v
  b0 : 0 ≤ b
  c0 : 0 ≤ c
  r0 : 0 ≤ r
  s0 : 0 ≤ s
  C0 : 0 ≤ c-k*q

abbrev Pop := Fin 6 → ℝ
namespace Coeff
variable (p : Coeff) (x : Pop)
def R0 := x 0 + p.q*x 5
def R1 := x 1 - p.f*x 4 + p.g*x 5
def R3 := x 3 - p.u*x 1 - p.v*x 4
def R4 := x 4 + p.k*x 0 + p.b*x 3 + p.c*x 5
def R5 := x 5 - p.r*x 1 - p.s*x 3
end Coeff

/-- The inputs are ordered 15, 39, 54, 60, 29. -/
structure Faces (p : Coeff) (a b c d e : Pop) : Prop where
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
  ra0 : p.R0 a = 0
  ra1 : p.R1 a = 0
  ra3 : p.R3 a = 0
  rb0 : p.R0 b = 0
  rb1 : p.R1 b = 0
  rb5 : p.R5 b = 0
  rc1 : p.R1 c = 0
  rc4 : p.R4 c = 0
  rc5 : p.R5 c = 0
  rd3 : p.R3 d = 0
  rd4 : p.R4 d = 0
  rd5 : p.R5 d = 0
  re0 : p.R0 e = 0
  re3 : p.R3 e = 0
  re4 : p.R4 e = 0
  fa : a 0 < 1
  fc : c 5 < 1
  fd : d 5 < 1
  lossA : p.R4 a < 0
  lossB : p.R3 b < 0
  lossC : p.R0 c < 0
  lossD : p.R1 d < 0
  lossE : p.R5 e < 0
  gainD : 0 < p.R0 d

def build (p : Coeff) (a b c d e : Pop) : Data :=
  ⟨p.f,p.g,p.u,p.v,p.b,p.c,p.r,p.s,p.k,p.q,
    a 3,b 1,b 5,-e 4,e 3,-d 4,d 3,-c 5,-d 5,-c 4,c 1⟩

namespace Faces
variable {p : Coeff} {a b c d e : Pop} (h : Faces p a b c d e)
include h

theorem coordinates :
    a 0 = -p.q ∧ a 1 = p.f-p.g ∧ b 0 = -p.q*b 5 ∧ e 0 = -p.q := by
  have A := h.ra0
  have B := h.ra1
  have C := h.rb0
  have D := h.re0
  simp only [Coeff.R0,Coeff.R1,h.a4,h.a5,h.e5] at A B C D
  exact ⟨by linarith only [A],by linarith only [B],by linarith only [C],by linarith only [D]⟩

theorem law : Law (build p a b c d e) := by
  obtain ⟨a0,a1,b0,e0⟩ := h.coordinates
  refine ⟨p.f0,p.g0,p.u0,p.v0,p.b0,p.c0,p.r0,p.s0,p.C0,?_,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change -1 < p.q
    linarith only [a0,h.fa]
  · exact neg_lt_neg h.fc
  · exact neg_lt_neg h.fd
  · have t := h.ra3
    simp only [Coeff.R3,a1,h.a4] at t
    dsimp only [build]
    linarith only [t]
  · have x := h.rb1
    have y := h.rb5
    simp only [Coeff.R1,Coeff.R5,h.b3,h.b4] at x y
    dsimp only [build]
    linarith only [x,congrArg (fun z => p.g*z) y]
  · have x := h.rb1
    have y := h.rb5
    simp only [Coeff.R1,Coeff.R5,h.b3,h.b4] at x y
    dsimp only [build]
    linarith only [congrArg (fun z => p.r*z) x,y]
  · have x := h.re4
    simp only [Coeff.R4,e0,h.e5] at x
    dsimp only [build,Data.C]
    linarith only [x]
  · have x := h.re3
    simp only [Coeff.R3,h.e1] at x
    dsimp only [build]
    linarith only [x]
  · have x := h.rd4
    simp only [Coeff.R4,h.d0] at x
    dsimp only [build]
    linarith only [x]
  · have x := h.rd3
    simp only [Coeff.R3,h.d1] at x
    dsimp only [build]
    linarith only [x]
  · have x := h.rd5
    simp only [Coeff.R5,h.d1] at x
    dsimp only [build]
    linarith only [x]
  · have x := h.rc1
    unfold Coeff.R1 at x
    dsimp only [build]
    linarith only [x]
  · have x := h.rc5
    simp only [Coeff.R5,h.c3] at x
    dsimp only [build]
    linarith only [x]
  · have x := h.rc4
    simp only [Coeff.R4,h.c0,h.c3] at x
    dsimp only [build]
    linarith only [x]
  · have x := h.lossA
    simp only [Coeff.R4,h.a4,h.a5,a0] at x
    dsimp only [build,Data.F,Data.C]
    linarith only [x]
  · have x := h.lossB
    simp only [Coeff.R3,h.b3,h.b4] at x
    dsimp only [build,Data.D]
    linarith only [x]
  · have x := h.lossD
    simp only [Coeff.R1,h.d1] at x
    dsimp only [build,Data.M]
    linarith only [x]
  · have x := h.lossE
    simp only [Coeff.R5,h.e5,h.e1] at x
    dsimp only [build,Data.L]
    linarith only [x]
  · have x := h.lossC
    simp only [Coeff.R0,h.c0] at x
    dsimp only [build,Data.N]
    linarith only [x]
  · have x := h.gainD
    simp only [Coeff.R0,h.d0] at x
    dsimp only [build,Data.Q]
    linarith only [x]

theorem product :
    (-p.R4 a)*(-p.R3 b)*(-p.R0 c)*(-p.R1 d)*(-p.R5 e) <
    p.R5 a*p.R4 b*p.R3 c*p.R0 d*p.R1 e := by
  obtain ⟨a0,a1,b0,_⟩ := h.coordinates
  have bound := h.law.product
  dsimp only [Data.F,Data.B,Data.E,Data.D,Data.P,Data.N,Data.M,Data.L,Data.Q,Data.K,
    Data.C,build] at bound
  simp only [Coeff.R0,Coeff.R1,Coeff.R3,Coeff.R4,Coeff.R5,a0,a1,b0,h.a4,h.a5,
    h.b3,h.b4,h.c0,h.c3,h.d0,h.d1,h.e1,h.e5]
  linarith only [bound]

theorem excludes {u v w y z : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hy : 0 < y) (hz : 0 < z)
    (a5 : 0 < p.R5 a) (b4 : 0 < p.R4 b) (c3 : 0 < p.R3 c) (e1 : 0 < p.R1 e)
    (m5 : u*p.R5 a + z*p.R5 e ≤ 0)
    (m4 : v*p.R4 b + u*p.R4 a ≤ 0)
    (m3 : w*p.R3 c + v*p.R3 b ≤ 0)
    (m0 : y*p.R0 d + w*p.R0 c ≤ 0)
    (m1 : z*p.R1 e + y*p.R1 d ≤ 0) : False := by
  have e5 : u*p.R5 a ≤ z*(-p.R5 e) := by linarith only [m5]
  have e4 : v*p.R4 b ≤ u*(-p.R4 a) := by linarith only [m4]
  have e3 : w*p.R3 c ≤ v*(-p.R3 b) := by linarith only [m3]
  have e0 : y*p.R0 d ≤ w*(-p.R0 c) := by linarith only [m0]
  have e' : z*p.R1 e ≤ y*(-p.R1 d) := by linarith only [m1]
  have i := mul_le_mul e5 e4 (mul_pos hv b4).le ((mul_pos hu a5).le.trans e5)
  have j := mul_le_mul e3 e0 (mul_pos hy h.gainD).le ((mul_pos hw c3).le.trans e3)
  have k := mul_le_mul j e' (mul_pos hz e1).le
    ((mul_pos (mul_pos hw c3) (mul_pos hy h.gainD)).le.trans j)
  have all := mul_le_mul i k
    (mul_pos (mul_pos (mul_pos hw c3) (mul_pos hy h.gainD)) (mul_pos hz e1)).le
    ((mul_pos (mul_pos hu a5) (mul_pos hv b4)).le.trans i)
  have lt := mul_lt_mul_of_pos_left h.product
    (mul_pos (mul_pos (mul_pos (mul_pos hu hv) hw) hy) hz)
  linarith only [all,lt]

end Faces

open Lean Elab Command in
run_cmd do
  for decl in #[``Faces.coordinates, ``Faces.law, ``Faces.product, ``Faces.excludes] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.FilteredPentagon
