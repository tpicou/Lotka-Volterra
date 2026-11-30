import Maths.SixSpeciesClassification.FiveSupportMixture
import Mathlib.Tactic.NormNum

/-! Exact realizations of both physical domains at zero invasion on face 49.
The points are deviations from the all-ones full equilibrium. -/
namespace Maths.SixSpeciesClassification.FiveSupportTransport.BoundaryExamples
open Face
noncomputable section

def rowTwo : Coeff :=
  ⟨2, 248, 3/4, 5, 10/3, 10, 14/5, 10, 3, 2, 8, 1/3, 0, 1/2, 1/2⟩

def rowTwoPoint : Face → Point
  | f12 => ![-1, -1, 121/114, 106/57, -1, -1]
  | f28 => ![-1, -1, 613/114, 434/57, 36/5, -1]
  | f41 => ![-28/87, -1, -1, 299/87, -1, -14/87]
  | f49 => ![-244/435, -1, -1, -1, 2/435, -122/435]
  | f50 => ![-1, 145/46, -1, -1, -1/69, 61/69]

theorem rowTwo_physical :
    Signs rowTwo ∧ (0 < rowTwo.l ∧ rowTwo.m = 0) ∧
    (∀ F, Resident rowTwo (residents F) (rowTwoPoint F)) ∧ Guards rowTwo rowTwoPoint ∧
    rate rowTwo (rowTwoPoint f49) 1 = 0 ∧
    (chart (effective rowTwo f49)).loss49 < 0 ∧
    rate rowTwo (rowTwoPoint f41) 4 < 0 ∧ rate rowTwo (rowTwoPoint f50) 3 < 0 ∧
    rate rowTwo (rowTwoPoint f12) 5 < 0 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · constructor <;> norm_num [rowTwo]
  · norm_num [rowTwo]
  · intro F
    cases F <;> constructor <;> intro r hr <;> fin_cases r <;>
      simp [residents] at hr <;> norm_num [rate,rowTwo,rowTwoPoint]
  · constructor <;> norm_num [rate,rowTwo,rowTwoPoint]
  all_goals norm_num [rate,rowTwo,rowTwoPoint,chart,effective,shear]

def rowFive : Coeff :=
  ⟨2, 3307/20, 4/3, 5, 10/3, 10, 14/5, 10, 3, 2, 8, 0, 1/50, 1/2, 1/2⟩

def rowFivePoint : Face → Point
  | f12 => ![-1, -1, 86/69, 43/46, -1, -1]
  | f28 => ![-1, -1, 6, 9/2, 36/5, -1]
  | f41 => ![-703/2175, -1, -1, 14983/4350, -1, -703/4350]
  | f49 => ![-407/725, -1, -1, -1, 1/145, -407/1450]
  | f50 => ![-1, 1421/487, -1, -1, -49/2435, 19943/24350]

theorem rowFive_physical :
    Signs rowFive ∧ (rowFive.l = 0 ∧ 0 < rowFive.m) ∧
    (∀ F, Resident rowFive (residents F) (rowFivePoint F)) ∧ Guards rowFive rowFivePoint ∧
    rate rowFive (rowFivePoint f49) 1 = 0 ∧
    (chart (effective rowFive f49)).loss49 > 0 ∧
    rate rowFive (rowFivePoint f41) 4 < 0 ∧ rate rowFive (rowFivePoint f50) 3 < 0 ∧
    rate rowFive (rowFivePoint f12) 5 < 0 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · constructor <;> norm_num [rowFive]
  · norm_num [rowFive]
  · intro F
    cases F <;> constructor <;> intro r hr <;> fin_cases r <;>
      simp [residents] at hr <;> norm_num [rate,rowFive,rowFivePoint]
  · constructor <;> norm_num [rate,rowFive,rowFivePoint]
  all_goals norm_num [rate,rowFive,rowFivePoint,chart,effective,shear]

end
end Maths.SixSpeciesClassification.FiveSupportTransport.BoundaryExamples
