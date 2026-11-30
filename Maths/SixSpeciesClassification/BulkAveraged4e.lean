import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Literal averaged4e matrix and physical selected-face mixture algebra.
This private development is not yet a complete exclusion theorem. -/
namespace Maths.SixSpeciesClassification.BulkAveraged4e
noncomputable section

structure Parameters where
  (a b c d e f g h i j k l u v t : ℝ)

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
  t : 0 ≤ p.t

abbrev State := Fin 6 → ℝ

def matrix (p : Parameters) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![-1,0,p.a,0,p.u,-p.b;
    0,-1,p.v,0,0,p.c;
    0,0,-1,-p.d,p.e,0;
    0,p.f,p.g,-1,0,0;
    0,-p.h,0,-p.i,-1,-p.j;
    p.k,0,p.t,0,p.l,-1]

def intrinsic (p : Parameters) : State := fun i => -∑ j, matrix p i j

def growth (p : Parameters) (x : State) : State := ![
  1-x 0+p.a*(x 2-1)+p.u*(x 4-1)-p.b*(x 5-1),
  1-x 1+p.v*(x 2-1)+p.c*(x 5-1),
  1-x 2-p.d*(x 3-1)+p.e*(x 4-1),
  1-x 3+p.f*(x 1-1)+p.g*(x 2-1),
  1-x 4-p.h*(x 1-1)-p.i*(x 3-1)-p.j*(x 5-1),
  1-x 5+p.k*(x 0-1)+p.t*(x 2-1)+p.l*(x 4-1)]

theorem growth_eq_perCapita (p : Parameters) (x : State) (i : Fin 6) :
    growth p x i = intrinsic p i + ∑ j, matrix p i j*x j := by
  fin_cases i <;> simp [growth,intrinsic,matrix,Fin.sum_univ_succ] <;> ring

namespace Parameters
def D (p : Parameters) : ℝ := 1+p.b*p.k
def q (p : Parameters) : ℝ := (p.k*p.a+p.t)/p.D
def zeta (p : Parameters) : ℝ := (p.k*p.u+p.l)/p.D
def alpha (p : Parameters) : ℝ := p.j/p.c
def r (p : Parameters) : ℝ := p.v+p.c*p.q
def z (p : Parameters) : ℝ := p.c*p.zeta
def T (p : Parameters) : ℝ := p.h+p.alpha
def N (p : Parameters) : ℝ := p.T+p.i*p.f
def J (p : Parameters) : ℝ := p.c*p.N
def C (p : Parameters) : ℝ := p.i*p.g+(p.h+p.i*p.f)*p.v
def R (p : Parameters) : ℝ := p.q+p.zeta
end Parameters
open Parameters

theorem parameter_signs (p : Parameters) (hp : Positive p) :
    0 < p.D ∧ 0 < p.q ∧ 0 < p.zeta ∧ 0 < p.alpha ∧
    0 < p.r ∧ 0 < p.z ∧ 0 < p.T ∧ 0 < p.N ∧ 0 < p.J ∧ 0 < p.C ∧ 0 < p.R := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl,hu,hv,ht⟩
  dsimp [D,q,zeta,alpha,r,z,T,N,J,C,R]
  repeat' constructor
  all_goals positivity

theorem actual_row05_identity (p : Parameters) (x : State) :
    p.k*growth p x 0+growth p x 5 =
      p.D*(1-x 5)+(p.k*p.a+p.t)*(x 2-1)+
        (p.k*p.u+p.l)*(x 4-1) := by
  simp [growth,D]
  ring

theorem normalized_row05 (p : Parameters) (hp : Positive p) (x : State) :
    (p.k/p.D)*growth p x 0+growth p x 5/p.D =
      (1-x 5)+p.q*(x 2-1)+p.zeta*(x 4-1) := by
  have hd := (parameter_signs p hp).1.ne'
  dsimp [q,zeta]
  field_simp
  exact actual_row05_identity p x

def Present (mask : ℕ) (i : Fin 6) : Prop := mask.testBit i.val = true
instance presentDecidable (mask : ℕ) (i : Fin 6) : Decidable (Present mask i) :=
  inferInstanceAs (Decidable (mask.testBit i.val = true))

structure FacePhysical (p : Parameters) (mask : ℕ) (x : State) : Prop where
  absent : ∀ i, ¬ Present mask i → x i=0
  positive : ∀ i, Present mask i → 0<x i
  resident : ∀ i, Present mask i → growth p x i=0

theorem FacePhysical.nonneg {p : Parameters} {mask : ℕ} {x : State}
    (hx : FacePhysical p mask x) (i : Fin 6) : 0 ≤ x i := by
  by_cases hi : Present mask i
  · exact (hx.positive i hi).le
  · rw [hx.absent i hi]

structure Weights where
  (s t u : ℝ)
  hs : 0 ≤ s
  ht : 0 ≤ t
  hu : 0 ≤ u
  normalized : s+t+u=1

def blend (w : Weights) (x y z : State) : State :=
  fun i => w.s*x i+w.t*y i+w.u*z i

theorem growth_blend (p : Parameters) (w : Weights) (x y z : State) (i : Fin 6) :
    growth p (blend w x y z) i =
      w.s*growth p x i+w.t*growth p y i+w.u*growth p z i := by
  fin_cases i <;> simp [growth,blend]
  · linear_combination -(1-p.a-p.u+p.b)*w.normalized
  · linear_combination -(1-p.v-p.c)*w.normalized
  · linear_combination -(1+p.d-p.e)*w.normalized
  · linear_combination -(1-p.f-p.g)*w.normalized
  · linear_combination -(1+p.h+p.i+p.j)*w.normalized
  · linear_combination -(1-p.k-p.t-p.l)*w.normalized

theorem weighted_eq (w x y : ℝ) (hw : 0 ≤ w)
    (h : 0<w → x=y) : w*x=w*y := by
  by_cases hz : w=0
  · simp [hz]
  · rw [h (lt_of_le_of_ne hw (Ne.symm hz))]

theorem weighted_nonneg (w x : ℝ) (hw : 0 ≤ w)
    (h : 0<w → 0≤x) : 0≤w*x := by
  by_cases hz : w=0
  · simp [hz]
  · exact mul_nonneg hw (h (lt_of_le_of_ne hw (Ne.symm hz)))

theorem blend_positive (w : Weights) (x y z : ℝ)
    (hx : 0<w.s → 0<x) (hy : 0<w.t → 0<y) (hz : 0<w.u → 0<z) :
    0<w.s*x+w.t*y+w.u*z := by
  have hs := weighted_nonneg w.s x w.hs (fun h => (hx h).le)
  have ht := weighted_nonneg w.t y w.ht (fun h => (hy h).le)
  have hu := weighted_nonneg w.u z w.hu (fun h => (hz h).le)
  by_cases h1 : 0<w.s
  · have := mul_pos h1 (hx h1); linarith only [this,ht,hu]
  by_cases h2 : 0<w.t
  · have := mul_pos h2 (hy h2); linarith only [this,hs,hu]
  have h3 : 0<w.u := by linarith only [w.normalized,h1,h2]
  have := mul_pos h3 (hz h3)
  linarith only [this,hs,ht]

/-- Resident/absent/positive facts of an actual terminal block mean. -/
structure TerminalPhysical (p : Parameters) (x : State) : Prop where
  absent1 : x 1=0
  nonneg0 : 0≤x 0
  nonneg5 : 0≤x 5
  positive2 : 0<x 2
  positive3 : 0<x 3
  positive4 : 0<x 4
  resident2 : growth p x 2=0
  resident3 : growth p x 3=0
  resident4 : growth p x 4=0

/-- Actual four block populations and original masses, without assuming any
derived rate sign or target comparison. Both source pools map into this. -/
structure ReducedMixture (p : Parameters) where
  (source fixed43 fixed58 terminal : State)
  (am bm dm cm : ℝ)
  ham : 0<am
  hbm : 0<bm
  hdm : 0<dm
  hcm : 0<cm
  source0 : growth p source 0=0
  source2 : growth p source 2=0
  source5 : growth p source 5=0
  physical43 : FacePhysical p 43 fixed43
  physical58 : FacePhysical p 58 fixed58
  physicalTerminal : TerminalPhysical p terminal
  saturated : ∀ i, am*growth p source i+bm*growth p fixed43 i+
    dm*growth p fixed58 i+cm*growth p terminal i≤0

end
end Maths.SixSpeciesClassification.BulkAveraged4e
