import Maths.SixSpeciesClassification.Hosts.C1NodeData

namespace C1Hosts
open Maths.Counterexample Maths.SixSpeciesClassification
open scoped Matrix
def A : Matrix (Fin 6) (Fin 6) ℝ := fun i j => baseQ i j
def r : State := fun i => rateQ i
def point (s : Fin 64) : State := fun i => pointQ s i

theorem base_regular : IsUnit A.det := by
  let B : Matrix (Fin 6) (Fin 6) ℝ := fun i j => inverseQ i j
  have right : A * B = 1 := by
    ext i j
    have eq := congrArg (fun q : ℚ => (q : ℝ)) (numeric_data.2.2.2.1 i j)
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [A,B,Rat.cast_sum,apply_ite] using eq
  have h : A.det * B.det = 1 := by simpa using congrArg Matrix.det right
  exact isUnit_iff_ne_zero.mpr (fun hz => by simp [hz] at h)

theorem growth_point (s : Fin 64) (i : Fin 6) : perCapita A r (point s) i = (growthQ s i : ℝ) := by
  simp [perCapita,A,r,point,growthQ,Rat.cast_sum]

end C1Hosts
