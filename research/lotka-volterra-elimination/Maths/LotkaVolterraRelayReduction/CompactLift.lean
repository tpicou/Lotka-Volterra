import Maths.SixSpeciesClassification.FourSaddle
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A common finite speed for the F2 shared-relay sign pattern. Three offsets
are chosen to protect the fast residents on a compact part of phase space. -/
namespace Maths.LotkaVolterraRelayReduction.CompactLift
noncomputable section

abbrev Slow := Fin 4 → ℝ
/-- Error and fast vectors use the order 7, 5, 6. -/
abbrev Fast := Fin 3 → ℝ
def offset : ℝ := 10^12
def cap : ℝ := 10^8

def reduced (x : Slow) : Slow :=
  ![-981802 - 6145*x 0 + 3072*x 1 - 576*x 2 + 18432*x 3,
    1964238 + 12288*x 0 - 6145*x 1 + 1152*x 2 - 36864*x 3,
    -5236894 - 32768*x 0 + 16384*x 1 - 3073*x 2 + 98336*x 3,
    491525 + 3072*x 0 - 1536*x 1 - 9217*x 3]

def linear (x : Slow) : Slow :=
  ![-6145*x 0 + 3072*x 1 - 576*x 2 + 18432*x 3,
    12288*x 0 - 6145*x 1 + 1152*x 2 - 36864*x 3,
    -32768*x 0 + 16384*x 1 - 3073*x 2 + 98336*x 3,
    3072*x 0 - 1536*x 1 - 9217*x 3]

def u (x : Slow) := 64*x 0-32*x 1+6*x 2-192*x 3
def h (x : Slow) : Fast :=
  ![offset+32*x 1+192*x 3, offset+64*x 0-32*x 1-192*x 3, offset+u x]
def T (e : Fast) : Slow := ![-96*e 2,192*e 2,-512*e 2,48*e 1]
def slowField (x : Slow) (e : Fast) : Slow := fun i => x i*(reduced x i+T e i)
def fastField (s : ℝ) (z e : Fast) : Fast :=
  ![-s*z 0*e 0,-s*z 1*(e 1+e 0),-s*z 2*(e 2-e 1)]
def dh (v : Slow) : Fast := ![32*v 1+192*v 3,64*v 0-32*v 1-192*v 3,u v]
def mass (x : Slow) := 512*x 0+128*x 1+9*x 2+3072*x 3
def qform (x : Slow) :=
  -(512*x 0*linear x 0+128*x 1*linear x 1+9*x 2*linear x 2+3072*x 3*linear x 3)
def weightedSq (x : Slow) := 512*(x 0)^2+128*(x 1)^2+9*(x 2)^2+3072*(x 3)^2
def slowSq (x : Slow) := (x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2
def fastSq (e : Fast) := (e 0)^2+(e 1)^2+(e 2)^2
def tube (e : Fast) : Prop := |e 0| ≤ 1 ∧ |e 1| ≤ 2 ∧ |e 2| ≤ 3

/-- The identities display all the off-diagonal interactions in the original
coordinates. In particular the compensations do not introduce any new arrow. -/
theorem original_rates (x : Slow) (z : Fast) :
    (fun i => reduced x i + T (z-h x) i) =
      ![-981802- x 0-96*(z 2-offset),1964238-x 1+192*(z 2-offset),
        -5236894-x 2+32*x 3-512*(z 2-offset),491525-x 3+48*(z 1-offset)] ∧
    (fun i => ![-(z-h x) 0,-((z-h x) 1+(z-h x) 0),-((z-h x) 2-(z-h x) 1)] i) =
      ![offset+32*x 1+192*x 3-z 0,2*offset+64*x 0-z 1-z 0,6*x 2+z 1-z 2] := by
  constructor <;> funext i <;> fin_cases i <;> simp [reduced,T,h,u] <;> ring

theorem square_identity (x : Slow) :
    qform x = weightedSq x + 768*(u x)^2+884448*x 2*x 3 := by
  simp [qform, linear, weightedSq,u]; ring

/-- Weighted Cauchy inequality in a form with only pruning-free squares. -/
theorem mass_square (x : Slow) : (mass x)^2 ≤ 3721*weightedSq x := by
  dsimp [mass,weightedSq]
  nlinarith only [sq_nonneg (x 0-x 1), sq_nonneg (x 0-x 2), sq_nonneg (x 0-x 3),
    sq_nonneg (x 1-x 2), sq_nonneg (x 1-x 3), sq_nonneg (x 2-x 3)]

/-- Strict inward pointing on the mass boundary, uniformly in the error tube. -/
theorem mass_inward (x : Slow) (e : Fast) (hx : ∀ i, 0 ≤ x i)
    (hM : mass x = cap) (he : tube e) : mass (slowField x e) < 0 := by
  have perturb (i : Fin 4) : T e i ≤ 1536 := by
    rcases he with ⟨h0,h1,h2⟩
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    fin_cases i <;> simp [T] <;> linarith
  have exactRate : mass (slowField x e) = -qform x-768*10228*u x +
      mass (fun i => x i*(![(86:ℝ),462,-158,581] i + T e i)) := by
    simp [mass,slowField,qform,reduced,linear,u]; ring
  have perturbSum : mass (fun i => x i*(![(86:ℝ),462,-158,581] i + T e i)) ≤
      2117*mass x := by
    have row (i : Fin 4) : x i*(![(86:ℝ),462,-158,581] i + T e i) ≤ x i*2117 := by
      apply mul_le_mul_of_nonneg_left _ (hx i)
      have p := perturb i
      fin_cases i <;> norm_num at * <;> linarith
    have r0 := row 0
    have r1 := row 1
    have r2 := row 2
    have r3 := row 3
    norm_num at r0 r1 r2 r3
    dsimp [mass]
    linear_combination 512*r0 + 128*r1 + 9*r2 + 3072*r3
  have c := mass_square x
  rw [hM] at c perturbSum
  norm_num [cap] at c perturbSum
  rw [exactRate,square_identity]
  nlinarith only [c, perturbSum, sq_nonneg (u x+5114), mul_nonneg (hx 2) (hx 3)]

/-- On all four target resident supports the reduced quadratic part has a
common strict Euclidean margin. This includes the one-way 3,4 block. -/
theorem target_dissipation (y : Slow)
    (hface : y 2 = 0 ∨ y 3 = 0 ∨ (y 0 = 0 ∧ y 1 = 0)) :
    slowSq y ≤ qform y := by
  rcases hface with h2 | h3 | ⟨h0,h1⟩
  · rw [square_identity]; dsimp [slowSq,weightedSq]; rw [h2]
    nlinarith only [sq_nonneg (y 0),sq_nonneg (y 1),sq_nonneg (y 3),sq_nonneg (u y)]
  · rw [square_identity]; dsimp [slowSq,weightedSq]; rw [h3]
    nlinarith only [sq_nonneg (y 0),sq_nonneg (y 1),sq_nonneg (y 2),sq_nonneg (u y)]
  · dsimp [slowSq,qform,linear]; rw [h0,h1]
    nlinarith only [sq_nonneg (y 2-16*y 3),sq_nonneg (y 3),sq_nonneg (y 2)]

theorem caps_slow (x : Slow) (hx : ∀ i, 0 ≤ x i) (hM : mass x ≤ cap)
    (i : Fin 4) : |x i| ≤ cap := by
  rw [abs_of_nonneg (hx i)]
  unfold mass at hM
  fin_cases i <;> norm_num <;> linarith [hx 0,hx 1,hx 2,hx 3]

theorem heights (x : Slow) (e z : Fast) (hx : ∀ i, |x i| ≤ cap) (he : tube e)
    (hz : z = h x+e) (j : Fin 3) : 9*offset/10 ≤ z j ∧ z j ≤ 11*offset/10 := by
  subst z
  rcases he with ⟨h0,h1,h2⟩
  have e0 := abs_le.mp h0
  have e1 := abs_le.mp h1
  have e2 := abs_le.mp h2
  have b0 := abs_le.mp (hx 0)
  have b1 := abs_le.mp (hx 1)
  have b2 := abs_le.mp (hx 2)
  have b3 := abs_le.mp (hx 3)
  norm_num [cap] at b0 b1 b2 b3
  fin_cases j <;> simp [h,u,offset] <;> constructor <;> linarith

end
end Maths.LotkaVolterraRelayReduction.CompactLift
