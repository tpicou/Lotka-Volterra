import Maths.SixSpeciesClassification.SchurCycle
import Mathlib.Analysis.Real.Sqrt

/-! Exact F2 reduction and contraction data, and a general two-missing-species
inequality used to find the equilibrium coordinates. -/
namespace Maths.SixSpeciesClassification.FourSaddle
open SchurCycle
noncomputable section

/-- The denominator is positive for the normalized contraction variable at a
pair-missing saddle. Equality in the displayed bound can occur only at the
zero of the square in its proof. -/
theorem sharp_pair_bound {u v : ℝ} (hu : 0 ≤ u) (hu₁ : u < 1) (hv : v < 1) :
    u*(1-u)/(1-v*u) ≤ 1/(1+Real.sqrt (1-v))^2 := by
  let s := Real.sqrt (1-v)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs₂ : s^2 = 1-v := Real.sq_sqrt (by linarith)
  have hd : 0 < 1-v*u := by nlinarith [mul_nonneg hu (sub_nonneg.mpr hv.le)]
  have hw : 0 < (1+s)^2 := sq_pos_of_pos (by linarith)
  change u*(1-u)/(1-v*u) ≤ 1/(1+s)^2
  apply (div_le_div_iff₀ hd hw).mpr
  have hid : 1-v*u-(1+s)^2*u*(1-u) = (1-(1+s)*u)^2 := by
    calc
      _ = (1-(1+s)*u)^2 + u*(1-v-s^2) := by ring
      _ = _ := by rw [hs₂]; ring
  have hn := (sq_nonneg (1-(1+s)*u))
  rw [← hid] at hn
  simpa [mul_comm, mul_left_comm, mul_assoc] using (sub_nonneg.mp hn)

def full : Model ℚ 6 where
  A := ![![-1,0,0,0,0,-96], ![0,-1,0,0,0,192], ![0,0,-1,32,0,-512],
    ![0,0,0,-1,48,0], ![64,-32,0,-192,-1,0], ![0,0,6,0,1,-1]]
  r := ![96000086,-191999538,511999842,-47999995,1010240,-12]

def reduced : Model ℚ 4 where
  A := ![![-6145,3072,-576,18432], ![12288,-6145,1152,-36864],
    ![-32768,16384,-3073,98336], ![3072,-1536,0,-9217]]
  r := ![-981802,1964238,-5236894,491525]

def equilibrium : Fin 4 → ℚ := ![86,462,2,5]
def fullEquilibrium : Fin 6 → ℚ := ![86,462,2,5,1000000,1000000]

def nodes : Fin 4 → Fin 4 → ℚ := ![
  ![965846/12289,5859534/12289,0,0],
  ![10519766/15361,0,0,4325381/15361],
  ![0,0,66150402/28323841,491525/9217],
  ![0,3201486/9217,1361762/9217,0]]

def expander : Fin 4 → Fin 4 := ![3,2,1,0]
def contractor : Fin 4 → Fin 4 := ![2,1,0,3]
def weights : Fin 4 → ℚ := ![281,53,3,1]
def margins : Fin 4 → ℚ := ![-95701/12289,-43799892/15361,-913772/439,-15882645/9217]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- Two exact logistic eliminations give the proposed four-species model. Both
models have their displayed positive equilibria. -/
theorem reduction :
    full.pivot = -1 ∧ full.reduce.pivot = -1 ∧
    (∀ i j, full.reduce.reduce.A i j = reduced.A i j) ∧
    (∀ i, full.reduce.reduce.r i = reduced.r i) ∧
    (∀ i, 0 < equilibrium i ∧ reduced.growth equilibrium i = 0) ∧
    (∀ i, 0 < fullEquilibrium i ∧ full.growth fullEquilibrium i = 0) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- At each node precisely the displayed two species are missing, with the
indicated strict signs. The characteristic margins use one common set of
positive weights. -/
theorem characteristic :
    (∀ i, 0 < weights i) ∧
    (∀ s i, 0 ≤ nodes s i ∧
      (nodes s i = 0 ↔ i = expander s ∨ i = contractor s) ∧
      (0 < reduced.growth (nodes s) i ↔ i = expander s) ∧
      (reduced.growth (nodes s) i < 0 ↔ i = contractor s)) ∧
    (∀ s, (∑ i, weights i * reduced.growth (nodes s) i) = margins s ∧ margins s < 0) := by
  decide +kernel

end
end Maths.SixSpeciesClassification.FourSaddle
