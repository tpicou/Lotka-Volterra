import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The literal normalized distinct family, with all four optional inputs. -/
namespace Maths.SixSpeciesClassification.BulkDistinct

structure Parameters where
  (a b c d e f g h i j k l m n t p : ℝ)

structure Positives (z : Parameters) : Prop where
  a : 0 < z.a
  b : 0 < z.b
  c : 0 < z.c
  d : 0 < z.d
  e : 0 < z.e
  f : 0 < z.f
  g : 0 < z.g
  h : 0 < z.h
  i : 0 < z.i
  j : 0 < z.j
  k : 0 < z.k
  l : 0 < z.l
  m : 0 ≤ z.m
  n : 0 ≤ z.n
  t : 0 ≤ z.t
  p : 0 ≤ z.p

namespace Parameters
def a0 (z : Parameters) := z.a+z.n+z.t
def d0 (z : Parameters) := z.d+z.m
def K (z : Parameters) := z.k+z.p
def P (z : Parameters) := 1+z.b*z.k
def Q (z : Parameters) := 1+z.c*z.h
def L (z : Parameters) := z.i+z.f*z.j
def R (z : Parameters) := 1+z.d*z.L
def VD (z : Parameters) := 1+z.l*(z.e*z.f+z.g)
def T (z : Parameters) := z.a0*z.k+z.l+z.p
def S0 (z : Parameters) := z.d0*z.P+z.e*z.T
def S (z : Parameters) := z.i+z.j*(z.f+z.g)
def q (z : Parameters) := z.i-z.j
def A1n (z : Parameters) := z.Q+z.c*z.S
def A3n (z : Parameters) := z.Q*(1+z.f+z.g)
def A4n (z : Parameters) := z.Q+z.S
def A0n (z : Parameters) := (1+z.b)*z.Q+(z.a*z.c+z.n)*z.S+z.t*(z.f+z.g)*z.Q
def A2n (z : Parameters) := (z.e-1)*z.Q-(z.d+z.c*z.m)*z.S
def A5n (z : Parameters) := z.Q*(1-z.k+z.l*(z.f+z.g))+z.p*z.c*z.S
def B2n (z : Parameters) := 1-z.e-z.m+z.d*z.S+z.d*z.h
def B3n (z : Parameters) := 1+z.g+z.e*z.f+z.d*z.i+z.d*z.g*z.i+z.d*z.f*z.j-z.d*z.f*z.h+z.f*z.m
def B4n (z : Parameters) := z.R+z.h+(z.e+z.m)*z.L+z.g*z.j
def B0n (z : Parameters) := (1-z.a+z.b)*z.R+z.t*(z.B3n-z.R)+z.n*(z.B4n-z.R)
def B1n (z : Parameters) := z.R+z.c*(z.h+(z.e+z.m)*z.L+z.g*z.j)
def B5n (z : Parameters) := (z.K+z.l-1)*z.R-z.l*z.B3n
def C0n (z : Parameters) := z.P-z.a0+z.b*(z.l+z.p)
def C2n (z : Parameters) := z.P-z.S0
def C5n (z : Parameters) := z.P-z.T
def C3n (z : Parameters) := z.P+z.f*z.S0+z.g*z.T
def C4n (z : Parameters) := z.P*(z.j-z.h-1)-z.i*z.S0
def D2n (z : Parameters) := (1-z.d0)*(1+z.l*z.g)+z.e*z.l*z.f-z.e*z.K
def D3n (z : Parameters) := z.VD+z.d0*z.f+z.K*(z.e*z.f+z.g)
def D5n (z : Parameters) := z.VD+z.d0*z.l*z.f-z.K
def D0oldn (z : Parameters) := (z.a0-1)*z.VD+z.b*z.d0*z.l*z.f-z.b*z.K
def D0n (z : Parameters) := z.D0oldn-z.t*z.D3n
def Li (z : Parameters) := z.d0*(1+z.l*z.g)+z.e*z.K
def Lj (z : Parameters) := z.f*(z.d0+z.e*z.K)+z.g*z.K
def D4n (z : Parameters) := z.VD*(1+z.h)+z.Li*z.i+z.Lj*z.j
def Zsource (z : Parameters) := z.k*(z.a*z.c+z.n)+z.p*z.c
def E0n (z : Parameters) := (z.P-z.t+z.b*z.l)*z.Q+(z.a*z.c+z.n-z.b*z.p*z.c)*z.q
def E1n (z : Parameters) := z.P*(z.Q+z.c*z.q)
def E4n (z : Parameters) := z.P*(z.Q+z.q)
def E5n (z : Parameters) := z.P*z.Q-(z.l+z.k*z.t)*z.Q+z.Zsource*z.q
def E2n (z : Parameters) := z.Q*(z.P-z.e*(z.l+z.k*z.t))+(z.d+z.c*z.m)*z.P*z.q+z.e*z.Zsource*z.q
def E3n (z : Parameters) := z.g*z.Zsource*z.q-z.Q*(z.P*(1+z.f)+z.g*(z.l+z.k*z.t))
def F1n (z : Parameters) := z.Q+z.c*z.q
def F4n (z : Parameters) := z.Q+z.q
def F5n (z : Parameters) := z.Q*(1-z.k-z.l)+z.p*z.c*z.q
def F0n (z : Parameters) := (z.P-z.t+z.b*z.l)*z.Q+(z.a*z.c+z.n-z.b*z.p*z.c)*z.q
def F2n (z : Parameters) := z.Q*(1-z.e*(z.k+z.l))+(z.d+z.c*z.m+z.e*z.p*z.c)*z.q
def F3n (z : Parameters) := z.g*z.p*z.c*z.q-z.Q*(1+z.f+z.g*(z.k+z.l))
def v0 (z : Parameters) := 1-z.K+z.l*(z.g+z.e*z.f)
def zeta (z : Parameters) := z.K-1-z.l*z.g
def omega (z : Parameters) := (1+z.f)*(z.K-1)-z.l*z.g
def Zcone (z : Parameters) := z.zeta*z.q+z.omega*z.j+z.l*z.f*z.h
def H50formal (z : Parameters) := (z.e+z.b)*z.C3n*z.D4n-z.g*(z.e-1)*z.C4n*z.D0oldn
def H50actual (z : Parameters) := (z.e+z.b)*z.C3n*z.D4n-z.g*(z.e-1)*z.C4n*z.D0n
end Parameters
open Parameters

abbrev State := Fin 6 → ℝ

def matrix (z : Parameters) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![-1,z.a,0,z.t,z.n,-z.b;
    0,-1,0,0,z.c,0;
    0,z.m,-1,0,z.d,z.e;
    0,0,-z.f,-1,0,-z.g;
    0,-z.h,-z.i,z.j,-1,0;
    z.k,z.p,0,z.l,0,-1]

def intrinsic (z : Parameters) : State := fun i => -∑ j, matrix z i j

def growth (z : Parameters) (x : State) : State := ![
  1-x 0+z.a*(x 1-1)+z.t*(x 3-1)+z.n*(x 4-1)-z.b*(x 5-1),
  1-x 1+z.c*(x 4-1),
  1-x 2+z.m*(x 1-1)+z.d*(x 4-1)+z.e*(x 5-1),
  1-x 3-z.f*(x 2-1)-z.g*(x 5-1),
  1-x 4-z.h*(x 1-1)-z.i*(x 2-1)+z.j*(x 3-1),
  1-x 5+z.k*(x 0-1)+z.p*(x 1-1)+z.l*(x 3-1)]

theorem growth_eq_perCapita (z : Parameters) (x : State) (i : Fin 6) :
    growth z x i = intrinsic z i + ∑ j, matrix z i j*x j := by
  fin_cases i <;> simp [growth,intrinsic,matrix,Fin.sum_univ_succ] <;> ring

def Present (mask : ℕ) (i : Fin 6) : Prop := mask.testBit i.val = true
instance presentDecidable (mask : ℕ) (i : Fin 6) : Decidable (Present mask i) :=
  inferInstanceAs (Decidable (mask.testBit i.val = true))

structure FacePhysical (z : Parameters) (mask : ℕ) (x : State) : Prop where
  absent : ∀ i, ¬Present mask i → x i=0
  positive : ∀ i, Present mask i → 0<x i
  resident : ∀ i, Present mask i → growth z x i=0

theorem P_pos {z : Parameters} (hz : Positives z) : 0<z.P := by
  dsimp [P]; have := hz.b; have := hz.k; positivity
theorem Q_pos {z : Parameters} (hz : Positives z) : 0<z.Q := by
  dsimp [Q]; have := hz.c; have := hz.h; positivity
theorem R_pos {z : Parameters} (hz : Positives z) : 0<z.R := by
  dsimp [R,L]; have := hz.d; have := hz.i; have := hz.f; have := hz.j; positivity
theorem VD_pos {z : Parameters} (hz : Positives z) : 0<z.VD := by
  dsimp [VD]; have := hz.l; have := hz.e; have := hz.f; have := hz.g; positivity
theorem a0_pos {z : Parameters} (hz : Positives z) : 0<z.a0 := by
  dsimp [a0]; have := hz.a; have := hz.n; have := hz.t; positivity
theorem d0_pos {z : Parameters} (hz : Positives z) : 0<z.d0 := by
  dsimp [d0]; have := hz.d; have := hz.m; positivity

end Maths.SixSpeciesClassification.BulkDistinct
