import Maths.SixSpeciesClassification.SchurCycle
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Positivity

/-! A robust trapping estimate for the three-axis Schur reduction. -/

namespace Maths.SixSpeciesClassification.SchurTrap

abbrev State := Fin 3 → ℝ

def mass (x : State) := x 0 + x 1 + x 2

def pairs (x : State) := x 0*x 1 + x 1*x 2 + x 2*x 0

def dispersion (x : State) := (x 0-x 1)^2 + (x 1-x 2)^2 + (x 2-x 0)^2

noncomputable def shareProduct (x : State) := x 0*x 1*x 2 / (mass x)^3

def rates (x : State) : State :=
  ![2-2*x 0-9*x 1+3*x 2, 2+3*x 0-2*x 1-9*x 2, 2-9*x 0+3*x 1-2*x 2]

def velocity (x d : State) : State := fun i => x i * (rates x i + d i)

noncomputable def logSlope (x d : State) := mass (fun i => rates x i + d i) -
  3 * mass (velocity x d) / mass x

/-- The two unperturbed identities, with no numerical approximation. -/
theorem mass_rate (x : State) : mass (velocity x 0) =
    2*mass x - 2*(mass x)^2 - 2*pairs x := by
  simp [mass, velocity, rates, pairs]
  ring

theorem log_rate (x : State) (hs : mass x ≠ 0) : logSlope x 0 = -dispersion x / mass x := by
  unfold logSlope
  rw [mass_rate]
  field_simp [hs]
  simp [mass, pairs, dispersion, rates]
  ring

/-- This is the actual derivative along the specified perturbed coordinate
equations. The logarithm of the product is written as a sum of logarithms. -/
theorem log_hasDerivAt (x : ℝ → State) (d : State) (t : ℝ) (hp : ∀ i, 0 < x t i)
    (hd : ∀ i, HasDerivAt (fun s => x s i) (velocity (x t) d i) t) :
    HasDerivAt (fun s => Real.log (x s 0) + Real.log (x s 1) + Real.log (x s 2) -
      3 * Real.log (mass (x s))) (logSlope (x t) d) t := by
  have hs : 0 < mass (x t) := by dsimp [mass]; linarith [hp 0, hp 1, hp 2]
  have hm := ((hd 0).add (hd 1)).add (hd 2)
  have h := (((((hd 0).log (hp 0).ne').add ((hd 1).log (hp 1).ne')).add
    ((hd 2).log (hp 2).ne')).sub ((hm.log hs.ne').const_mul 3))
  convert h using 1
  · rfl
  dsimp [logSlope, mass, velocity]
  field_simp [(hp 0).ne', (hp 1).ne', (hp 2).ne',
    show x t 0 + x t 1 + x t 2 ≠ 0 from hs.ne']

private theorem disparity {x y z S : ℝ} (hS : S = x+y+z) (hs : 0 < S) (hsx : x ≤ 3*S/10) :
    S^2/200 ≤ (x-y)^2 + (y-z)^2 + (z-x)^2 := by
  have h : (S/10)^2 ≤ (S-3*x)^2 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith
  rw [hS] at h ⊢
  nlinarith [sq_nonneg (y-z)]

/-- A uniform gap from the equal-composition line throughout the low-product
region, including its boundary faces. -/
theorem dispersion_gap (x : State) (hs : 0 < mass x)
    (hH : shareProduct x ≤ 1/54) : (mass x)^2/200 ≤ dispersion x := by
  let S := mass x
  have low : x 0 ≤ 3*S/10 ∨ x 1 ≤ 3*S/10 ∨ x 2 ≤ 3*S/10 := by
    by_contra! h
    have hpos : 0 < 3*S/10 := by dsimp [S]; positivity
    have hprod : (3*S/10)*(3*S/10)*(3*S/10) < x 0*x 1*x 2 := by gcongr <;> tauto
    have hh := (div_le_iff₀ (pow_pos hs 3)).mp hH
    change x 0*x 1*x 2 ≤ 1/54*S^3 at hh
    nlinarith [pow_pos (show 0 < S from hs) 3]
  rcases low with h | h | h
  · exact disparity rfl hs h
  · have hi := disparity (x := x 1) (y := x 2) (z := x 0) (S := S)
      (by dsimp [S, mass]; ring) hs h
    dsimp [dispersion]
    linarith
  · have hi := disparity (x := x 2) (y := x 0) (z := x 1) (S := S)
      (by dsimp [S, mass]; ring) hs h
    dsimp [dispersion]
    linarith

private theorem bounded_forcing (x d : State) (hn : ∀ i, 0 ≤ x i)
    (hd : ∀ i, |d i| ≤ 1/4800) :
    -(mass x)/4800 ≤ mass (fun i => x i*d i) ∧
    mass (fun i => x i*d i) ≤ mass x/4800 := by
  have each (i : Fin 3) : x i * (-(1/4800)) ≤ x i*d i ∧ x i*d i ≤ x i*(1/4800) :=
    ⟨mul_le_mul_of_nonneg_left (abs_le.mp (hd i)).1 (hn i),
     mul_le_mul_of_nonneg_left (abs_le.mp (hd i)).2 (hn i)⟩
  simp only [mass]
  constructor <;> linarith [each 0, each 1, each 2]

/-- Strict inward signs for the two total-density boundaries. -/
theorem mass_walls (x d : State) (hn : ∀ i, 0 ≤ x i)
    (hd : ∀ i, |d i| ≤ 1/4800) :
    (mass x = 1/2 → 0 < mass (velocity x d)) ∧
    (mass x = 2 → mass (velocity x d) < 0) := by
  have h := bounded_forcing x d hn hd
  have hP : 0 ≤ pairs x := by
    dsimp [pairs]
    positivity [hn 0, hn 1, hn 2]
  have hub : 3 * pairs x ≤ (mass x)^2 := by
    dsimp [pairs, mass]
    nlinarith [sq_nonneg (x 0-x 1), sq_nonneg (x 1-x 2), sq_nonneg (x 2-x 0)]
  have hsum : mass (velocity x d) =
      2*mass x - 2*(mass x)^2 - 2*pairs x + mass (fun i => x i*d i) := by
    rw [← mass_rate]
    simp [mass, velocity]
    ring
  constructor <;> intro hs <;> rw [hs] at h hub hsum <;> linarith

theorem robust_log_contraction (x d : State) (hn : ∀ i, 0 ≤ x i) (hs : 1/2 ≤ mass x)
    (hH : shareProduct x ≤ 1/54) (hd : ∀ i, |d i| ≤ 1/4800) :
    logSlope x d ≤ -(1/800) := by
  have hs' : 0 < mass x := by linarith
  have gap := dispersion_gap x hs' hH
  have exact_rate := (eq_div_iff hs'.ne').mp (log_rate x hs'.ne')
  have forces := bounded_forcing x d hn hd
  have hdiff : (logSlope x d - logSlope x 0) * mass x =
      mass d * mass x - 3 * mass (fun i => x i * d i) := by
    unfold logSlope
    field_simp [hs'.ne']
    simp [mass, velocity]
    ring
  have hsum : mass d ≤ 3/4800 := by
    dsimp [mass]
    linarith [(abs_le.mp (hd 0)).2, (abs_le.mp (hd 1)).2, (abs_le.mp (hd 2)).2]
  apply (mul_le_mul_iff_left₀ hs').mp
  have hsquare : mass x / 2 ≤ (mass x)^2 := by nlinarith [mul_nonneg hs'.le (sub_nonneg.mpr hs)]
  nlinarith [mul_le_mul_of_nonneg_right hsum hs'.le, forces.1]

end Maths.SixSpeciesClassification.SchurTrap
