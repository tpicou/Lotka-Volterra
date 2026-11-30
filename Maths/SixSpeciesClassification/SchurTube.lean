import Maths.SixSpeciesClassification.SchurTrap
import Mathlib.Tactic.IntervalCases

/-! Strict inward inequalities for the concrete, finite row speeds of the
six-species Schur examples. -/

namespace Maths.SixSpeciesClassification.SchurTube
open Maths.SixSpeciesClassification.SchurTrap
open Maths.SixSpeciesClassification.SchurCycle

noncomputable section

abbrev FullState := Fin 6 → ℝ

def width : ℝ := 1/1000000

def resident (e : ℝ) (x E : State) : State :=
  ![100 + e*(-x 0-9*x 1+3*x 2)/4 + E 0,
    100 + e*(3*x 0-x 1-9*x 2)/4 + E 1-3*E 0,
    100 + e*(9*x 0-3*x 1+x 2)/4 + E 2+3*E 1-9*E 0]

def combine (x w : State) : FullState := ![x 0,x 1,x 2,w 0,w 1,w 2]

def perturb (e : ℝ) (E : State) : State :=
  ![4*e*E 0, 4*e*(E 1-3*E 0), -4*e*(E 2+3*E 1-9*E 0)]

def fastVelocity (w E : State) : State :=
  ![1000000*w 0*(-28*E 0+9*E 1+3*E 2), -1000000000*w 1*E 1,
    -100000000000*w 2*E 2]

def errorVelocity (e : ℝ) (u' w' : State) : State :=
  ![w' 0-e*(-u' 0-9*u' 1+3*u' 2)/4,
    w' 1+7*e*u' 1+3*w' 0, w' 2-7*e*u' 2-3*w' 1]

def speed : Fin 6 → ℝ := ![1,1,1,1000000,1000000000,100000000000]

def slow (z : FullState) : State := ![z 0, z 1, z 2]

def errors (e : ℝ) (z : FullState) : State :=
  ![z 3-100-e*(-z 0-9*z 1+3*z 2)/4, z 4-(400-7*e*z 1-3*z 3),
    z 5-(-200+7*e*z 2+3*z 4)]

/-- The original coordinates and the three deviation coordinates are related
by an invertible affine change. -/
theorem state_reconstruction (e : ℝ) (z : FullState) :
    combine (slow z) (resident e (slow z) (errors e z)) = z := by
  funext i
  fin_cases i <;> norm_num [combine, slow, resident, errors] <;> ring

def initialSlow : State := ![1/10, 1/10, 4/5]

def initial (e : ℝ) : FullState := combine initialSlow (resident e initialSlow 0)

theorem initial_strict {e : ℝ} (he : e = 1 ∨ e = -1) :
    (∀ i, 0 < initial e i) ∧ mass (slow (initial e)) = 1 ∧
    shareProduct (slow (initial e)) = 1/125 ∧ (∀ i, errors e (initial e) i = 0) := by
  rcases he with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (try intro i; fin_cases i) <;>
    norm_num [initial, initialSlow, mass, shareProduct, errors, combine, resident, slow]

/-- The full original six-dimensional vector field is exactly the stated
perturbed slow field and the three fast-coordinate equations. -/
theorem full_field {e : ℝ} (he : e = 1 ∨ e = -1) (x E : State) :
    let w := resident e x E
    let z := combine x w
    ∀ i, speed i * z i * (six e).growth z i =
      combine (velocity x (perturb e E)) (fastVelocity w E) i := by
  dsimp only
  rcases he with rfl | rfl <;> intro i <;> fin_cases i <;>
    norm_num [six, Model.growth, Fin.sum_univ_succ, combine, resident, velocity,
      rates, fastVelocity, perturb, speed] <;> ring_nf <;> simp

/-- The fast strip bounds imply positive bounded resident densities and
a per-capita perturbation within the slow contraction tolerance. -/
theorem tube_bounds {e : ℝ} (he : e = 1 ∨ e = -1) (x E : State)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 2) (hE : ∀ i, |E i| ≤ width) :
    (∀ i, 80 ≤ resident e x E i ∧ resident e x E i ≤ 120) ∧
    (∀ i, |perturb e E i| ≤ 1/4800) := by
  have h0 := abs_le.mp (hE 0)
  have h1 := abs_le.mp (hE 1)
  have h2 := abs_le.mp (hE 2)
  norm_num [width] at h0 h1 h2
  rcases he with rfl | rfl <;> constructor <;> intro i <;> (try apply abs_le.mpr) <;>
    fin_cases i <;> norm_num [resident, perturb] <;> constructor <;> linarith [hx 0, hx 1, hx 2]

private theorem slow_bdd (x d : State) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 2)
    (hd : ∀ i, |d i| ≤ 1/4800) (i : Fin 3) : |velocity x d i| ≤ 62 := by
  have hi : |rates x i + d i| ≤ 31 := by
    have dd := abs_le.mp (hd i)
    fin_cases i <;> norm_num [rates, abs_le] at * <;>
      constructor <;> linarith [hx 0, hx 1, hx 2]
  rw [velocity, abs_mul, abs_of_nonneg (hx i).1]
  exact (mul_le_mul (hx i).2 hi (abs_nonneg _) (by norm_num)).trans (by norm_num)

private theorem fast_bdd (w E : State) (hw : ∀ i, 80 ≤ w i ∧ w i ≤ 120)
    (hE : ∀ i, |E i| ≤ width) :
    |fastVelocity w E 0| ≤ 4800 ∧ |fastVelocity w E 1| ≤ 120000 := by
  have h : |-28*E 0+9*E 1+3*E 2| ≤ 40*width := by
    have h0 := abs_le.mp (hE 0)
    have h1 := abs_le.mp (hE 1)
    have h2 := abs_le.mp (hE 2)
    apply abs_le.mpr
    constructor <;> linarith
  have h0 : |w 0| ≤ 120 := (abs_le.mpr ⟨by linarith [hw 0], (hw 0).2⟩)
  have h1 : |w 1| ≤ 120 := (abs_le.mpr ⟨by linarith [hw 1], (hw 1).2⟩)
  have p0 := mul_le_mul h0 h (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 120)
  have p1 := mul_le_mul h1 (hE 1) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 120)
  norm_num [fastVelocity, abs_mul, width] at p0 p1 ⊢
  constructor <;> nlinarith

/-- Strict inward signs on both sides of each of the three fast strips. This
theorem covers every state in the entire region, not only its equilibria. -/
theorem fast_walls {e : ℝ} (he : e = 1 ∨ e = -1) (x E : State)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 2) (hE : ∀ i, |E i| ≤ width) :
    let w := resident e x E
    let V := errorVelocity e (velocity x (perturb e E)) (fastVelocity w E)
    ∀ i, (E i = width → V i < 0) ∧ (E i = -width → 0 < V i) := by
  let w := resident e x E
  let du := velocity x (perturb e E)
  let dw := fastVelocity w E
  have ⟨hw,hd⟩ := tube_bounds he x E hx hE
  have hv (i : Fin 3) : -62 ≤ du i ∧ du i ≤ 62 := abs_le.mp (slow_bdd x _ hx hd i)
  obtain ⟨hfa,hfb⟩ := fast_bdd w E hw hE
  have hf0 : -4800 ≤ dw 0 ∧ dw 0 ≤ 4800 := abs_le.mp hfa
  have hf1 : -120000 ≤ dw 1 ∧ dw 1 ≤ 120000 := abs_le.mp hfb
  have e1 := abs_le.mp (hE 1)
  have e2 := abs_le.mp (hE 2)
  have wpos (i : Fin 3) : 80 ≤ w i := (hw i).1
  have f0p (h : E 0 = width) : dw 0 ≤ -1280 := by
    have z : -28*E 0 + 9*E 1 + 3*E 2 ≤ -16*width := by rw [h]; linarith
    have q := mul_le_mul_of_nonneg_left z (show 0 ≤ w 0 by linarith [wpos 0])
    change 1000000*w 0*(-28*E 0+9*E 1+3*E 2) ≤ -1280
    norm_num [width] at q
    nlinarith [wpos 0]
  have f0n (h : E 0 = -width) : 1280 ≤ dw 0 := by
    have z : 16*width ≤ -28*E 0 + 9*E 1 + 3*E 2 := by rw [h]; linarith
    have q := mul_le_mul_of_nonneg_left z (show 0 ≤ w 0 by linarith [wpos 0])
    change 1280 ≤ 1000000*w 0*(-28*E 0+9*E 1+3*E 2)
    norm_num [width] at q
    nlinarith [wpos 0]
  have f1p (h : E 1 = width) : dw 1 ≤ -80000 := by
    change -1000000000*w 1*E 1 ≤ -80000
    rw [h]; dsimp [width]; linarith [wpos 1]
  have f1n (h : E 1 = -width) : 80000 ≤ dw 1 := by
    change 80000 ≤ -1000000000*w 1*E 1
    rw [h]; dsimp [width]; linarith [wpos 1]
  have f2p (h : E 2 = width) : dw 2 ≤ -8000000 := by
    change -100000000000*w 2*E 2 ≤ -8000000
    rw [h]; dsimp [width]; linarith [wpos 2]
  have f2n (h : E 2 = -width) : 8000000 ≤ dw 2 := by
    change 8000000 ≤ -100000000000*w 2*E 2
    rw [h]; dsimp [width]; linarith [wpos 2]
  change ∀ i, (E i = width → errorVelocity e du dw i < 0) ∧
              (E i = -width → 0 < errorVelocity e du dw i)
  intro i
  fin_cases i
  · constructor <;> intro h <;> rcases he with ee | ee <;> rw [ee] <;>
      norm_num [errorVelocity] <;> first
      | linarith [f0p h, hv 0, hv 1, hv 2]
      | linarith [f0n h, hv 0, hv 1, hv 2]
  · constructor <;> intro h <;> rcases he with ee | ee <;> rw [ee] <;>
      norm_num [errorVelocity] <;> first
      | linarith [f1p h, hv 1, hf0]
      | linarith [f1n h, hv 1, hf0]
  · constructor <;> intro h <;> rcases he with ee | ee <;> rw [ee] <;>
      norm_num [errorVelocity] <;> first
      | linarith [f2p h, hv 2, hf1]
      | linarith [f2n h, hv 2, hf1]

end
end Maths.SixSpeciesClassification.SchurTube
