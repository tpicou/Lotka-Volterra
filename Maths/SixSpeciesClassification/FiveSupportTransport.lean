import Mathlib.Data.Fin.VecNotation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Physical row substitutions for H03 and H11. A point y records
deviations from the positive full equilibrium, normalized to one. -/
namespace Maths.SixSpeciesClassification.FiveSupportTransport
noncomputable section

structure Coeff where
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
  s : ℝ

abbrev Point := Fin 6 → ℝ

def rate (p : Coeff) (y : Point) : Point :=
  ![-y 0+p.a*y 5, -y 1-p.b*y 4-p.n*y 5, p.l*y 0-y 2+p.c*y 3,
    -p.s*y 0-p.d*y 2-y 3+p.e*y 4-p.f*y 5, p.g*y 1-y 4-p.h*y 5,
    -p.i*y 0+p.m*y 2+p.j*y 3+p.k*y 4-y 5]

inductive Face | f12 | f28 | f41 | f49 | f50
  deriving DecidableEq

def residents : Face → Finset (Fin 6)
  | .f12 => {2,3}
  | .f28 => {2,3,4}
  | .f41 => {0,3,5}
  | .f49 => {0,4,5}
  | .f50 => {1,4,5}

structure Resident (p : Coeff) (S : Finset (Fin 6)) (y : Point) : Prop where
  absent : ∀ i, i ∉ S → y i = -1
  present : ∀ i ∈ S, -1 < y i
  equation : ∀ i ∈ S, rate p y i = 0

/-- Dropping species 1 from 14 gives a physical point on 12 and can only
lower growth in each of the five rows used in the mixture. -/
theorem drop_source (p : Coeff) (y : Point) (hg : 0 ≤ p.g)
    (hy : Resident p {1,2,3} y) :
      let z := Function.update y 1 (-1)
    Resident p (residents .f12) z ∧ ∀ i : Fin 6, i ≠ 1 → rate p z i ≤ rate p y i := by
  have eqn := hy.equation
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i hi
    by_cases h : i = 1
    · simp [h]
    · rw [Function.update_of_ne h]
      apply hy.absent
      simpa [residents, h] using hi
  · intro i hi
    have h : i ≠ 1 := by intro he; subst i; simp [residents] at hi
    rw [Function.update_of_ne h]
    exact hy.present i (by simp_all [residents])
  · intro i hi
    fin_cases i <;> simp [residents] at hi
    · simpa [rate, Function.update] using eqn 2 (by decide)
    · simpa [rate, Function.update] using eqn 3 (by decide)
  · intro i hi
    have hpos := hy.present 1 (by decide)
    fin_cases i <;> simp_all [rate, Function.update]
    linarith [mul_nonneg hg (show 0 ≤ y 1+1 by linarith)]

def shear (p : Coeff) : Coeff :=
  {p with b := (p.h*p.b-p.n)/(p.h+p.n*p.g), n := 0}

theorem shear_row (p : Coeff) (y : Point) (hd : p.h+p.n*p.g ≠ 0) :
    (p.h+p.n*p.g)*rate (shear p) y 1 = p.h*rate p y 1-p.n*rate p y 4 := by
  simp [rate, shear]
  field_simp
  ring

/-- At the weak guard on 49 both denominators and the new loss coefficient
are strictly positive, even when the missing-species growth vanishes. -/
theorem shear_positive (p : Coeff) (y : Point) (hy : Resident p (residents .f49) y)
    (ha : 0 < p.a) (hb : 0 < p.b) (hg : 0 < p.g) (hh : 0 < p.h)
    (hi : 0 < p.i) (hj : 0 < p.j) (hk : 0 < p.k) (hm : 0 ≤ p.m) (hn : 0 ≤ p.n)
    (guard : rate p y 1 ≤ 0) : 0 < (shear p).b ∧ rate (shear p) y 1 ≤ 0 := by
  have r0 := hy.equation 0 (by decide)
  have r4 := hy.equation 4 (by decide)
  have r5 := hy.equation 5 (by decide)
  have a1 := hy.absent 1 (by decide)
  have a2 := hy.absent 2 (by decide)
  have a3 := hy.absent 3 (by decide)
  have he := shear_row p y (by positivity)
  rw [r4, mul_zero, sub_zero] at he
  have hd : 0 < p.h+p.n*p.g := by positivity
  have low : rate (shear p) y 1 ≤ 0 := by
    by_contra! h
    linarith only [he, mul_pos hd h, mul_nonpos_of_nonneg_of_nonpos hh.le guard]
  simp [rate,a1,a2,a3] at r0 r4 r5 guard
  have sol : (1+p.a*p.i+p.k*p.h)*y 5 = -(p.j+p.k*p.g+p.m) := by
    linear_combination p.i*r0 - p.k*r4 - r5
  have y5 : y 5 < 0 := by
    by_contra! h
    linarith [mul_nonneg (by positivity : 0 ≤ 1+p.a*p.i+p.k*p.h) h, mul_pos hk hg]
  have y4 : 0 < y 4 := by
    by_contra! hy4
    linarith [mul_nonpos_of_nonneg_of_nonpos hb.le hy4, mul_nonpos_of_nonneg_of_nonpos hn y5.le]
  refine ⟨?_, low⟩
  simp [rate, shear, a1] at low
  by_contra! h
  change (p.h*p.b-p.n)/(p.h+p.n*p.g) ≤ 0 at h
  linarith [mul_nonpos_of_nonpos_of_nonneg h y4.le]

def effective (p : Coeff) (F : Face) : Coeff :=
  {shear p with s := 0, f := match F with
    | .f12 | .f28 => p.f+p.s
    | _ => p.f+p.a*p.s}

private theorem terminal_row (p : Coeff) (y : Point) :
    rate p y 3 = (-p.d*y 2-y 3+p.e*y 4-(p.f+p.a*p.s)*y 5) + p.s*rate p y 0 := by
  simp [rate]
  ring

/-- The source and terminal coefficients act on the same physical points.
At 50 the reference row is smaller by precisely s times the row-0 guard. -/
theorem effective_rows (p : Coeff) (F : Face) (y : Point) (hy : Resident p (residents F) y)
    (hd : 0 < p.h+p.n*p.g) :
    Resident (effective p F) (residents F) y ∧
    (∀ i : Fin 6, i ≠ 1 → rate p y i = rate (effective p F) y i +
      if F = .f50 ∧ i = 3 then p.s*rate p y 0 else 0) := by
  have fourth : rate p y 3 = rate (effective p F) y 3 +
      (if F = .f50 then p.s*rate p y 0 else 0) := by
    cases F
    all_goals first
      | have h0 := hy.absent 0 (by decide)
        have h5 := hy.absent 5 (by decide)
        simp [rate,effective,shear,h0,h5]; ring
      | have h0 := hy.equation 0 (by decide)
        simpa [effective,shear,rate] using (terminal_row p y).trans (by rw [h0]; ring)
      | simpa [effective,shear,rate] using terminal_row p y
  have same (i : Fin 6) (hi : i ≠ 1) : rate p y i = rate (effective p F) y i +
      (if F = .f50 ∧ i = 3 then p.s*rate p y 0 else 0) := by
    fin_cases i <;> first | exact False.elim (hi rfl) | simpa using fourth | simp [rate,effective,shear]
  refine ⟨⟨hy.absent,hy.present,?_⟩,same⟩
  intro i hi
  by_cases hr : i = 1
  · subst i
    cases F <;> simp [residents] at hi
    have e := shear_row p y hd.ne'
    rw [hy.equation 1 (by decide),hy.equation 4 (by decide)] at e
    have hz := (mul_eq_zero.mp (by simpa using e : (p.h+p.n*p.g)*rate (shear p) y 1 = 0)).resolve_left hd.ne'
    exact hz
  · have no : ¬ (F = .f50 ∧ i = 3) := by
      rintro ⟨rfl,rfl⟩
      simp [residents] at hi
    simpa [no,hy.equation _ hi] using (same i hr).symm

end
end Maths.SixSpeciesClassification.FiveSupportTransport
