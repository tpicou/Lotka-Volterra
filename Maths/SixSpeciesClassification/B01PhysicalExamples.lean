import Maths.SixSpeciesClassification.B01YFaces
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! Rational examples of the simultaneous B01 face and invasion hypotheses.
Abundances are normalized to a full equilibrium of one in every species. -/
namespace Maths.SixSpeciesClassification.B01PhysicalExamples
open BulkDistinct B01Pooled
noncomputable section

def zeroBoundary : Parameters := ⟨0, 1/8, 1/8, 1/8, 1/8, 1/8, 1/8, 1/8, 1/8, 1/8, 1/8, 1/8, 1/8, 0, 0, 1/8⟩

def zeroBoundaryPoint : ℕ → State
  | 26 => ![0, 53/52, 0, 5/4, 15/13, 0]
  | 27 => ![9/8, 53/52, 0, 5/4, 15/13, 0]
  | 28 => ![0, 0, 402/521, 601/521, 611/521, 0]
  | 37 => ![68/65, 0, 183/260, 0, 0, 41/65]
  | 44 => ![0, 0, 367/521, 564/521, 0, 331/521]
  | 50 => ![0, 1, 0, 0, 1, 3/4]
  | 51 => ![66/65, 1, 0, 0, 1, 57/65]
  | _ => 0

/-- The m, p, x class 1ecd12c20 has a = n = t = 0. Both source faces and both
terminal faces exist and all four required invasions are strictly positive. -/
theorem zeroBoundary_physical :
    Base zeroBoundary ∧
    (zeroBoundary.a = 0 ∧ zeroBoundary.n = 0 ∧ zeroBoundary.t = 0) ∧
    FacePhysicalX zeroBoundary (1/8) 26 (zeroBoundaryPoint 26) ∧
    FacePhysicalX zeroBoundary (1/8) 27 (zeroBoundaryPoint 27) ∧
    FacePhysicalX zeroBoundary (1/8) 28 (zeroBoundaryPoint 28) ∧
    FacePhysicalX zeroBoundary (1/8) 37 (zeroBoundaryPoint 37) ∧
    FacePhysicalX zeroBoundary (1/8) 44 (zeroBoundaryPoint 44) ∧
    FacePhysicalX zeroBoundary (1/8) 50 (zeroBoundaryPoint 50) ∧
    FacePhysicalX zeroBoundary (1/8) 51 (zeroBoundaryPoint 51) ∧
    0 < growthX zeroBoundary (1/8) (zeroBoundaryPoint 26) 5 ∧
    0 < growthX zeroBoundary (1/8) (zeroBoundaryPoint 28) 0 ∧
    0 < growthX zeroBoundary (1/8) (zeroBoundaryPoint 37) 3 ∧
    0 < growthX zeroBoundary (1/8) (zeroBoundaryPoint 44) 4 := by
  repeat' apply And.intro
  · constructor <;> norm_num [zeroBoundary]
  all_goals first
    | rfl
    | (constructor <;> intro i hi <;> fin_cases i <;>
        first | exact absurd hi (by decide) | norm_num [zeroBoundary, zeroBoundaryPoint, growthX, growth])
    | norm_num [zeroBoundary, zeroBoundaryPoint, growthX, growth]

def yExample : Parameters := ⟨0, 1/8, 1/8, 1/8, 1/8, 1/8, 1/8, 1/8, 1/8, 1/8, 1/8, 1/8, 0, 1/8, 0, 0⟩

def yExamplePoint : ℕ → State
  | 26 => ![0, 233/260, 0, 5/4, 76/65, 0]
  | 28 => ![0, 0, 466/521, 593/521, 602/521, 0]
  | 37 => ![58/65, 0, 223/260, 0, 0, 56/65]
  | 44 => ![0, 0, 448/521, 538/521, 0, 458/521]
  | 49 => ![67/65, 0, 0, 0, 9/8, 457/520]
  | 51 => ![4298/4225, 57/65, 0, 0, 66/65, 3706/4225]
  | _ => 0

/-- The n, y class 2cd9b0810 has a = m = p = 0. Either terminal can be used
with the other assigned zero weight, as in the 40 applications of the y theorem. -/
theorem yExample_physical :
    Base yExample ∧
    (yExample.a = 0 ∧ yExample.m = 0 ∧ yExample.p = 0) ∧
    FacePhysicalXY yExample 0 (1/8) 26 (yExamplePoint 26) ∧
    FacePhysicalXY yExample 0 (1/8) 28 (yExamplePoint 28) ∧
    FacePhysicalXY yExample 0 (1/8) 37 (yExamplePoint 37) ∧
    FacePhysicalXY yExample 0 (1/8) 44 (yExamplePoint 44) ∧
    FacePhysicalXY yExample 0 (1/8) 49 (yExamplePoint 49) ∧
    FacePhysicalXY yExample 0 (1/8) 51 (yExamplePoint 51) ∧
    0 < growthXY yExample 0 (1/8) (yExamplePoint 26) 5 ∧
    0 < growthXY yExample 0 (1/8) (yExamplePoint 28) 0 ∧
    0 < growthXY yExample 0 (1/8) (yExamplePoint 37) 3 ∧
    0 < growthXY yExample 0 (1/8) (yExamplePoint 44) 4 := by
  repeat' apply And.intro
  · constructor <;> norm_num [yExample]
  all_goals first
    | rfl
    | (constructor <;> intro i hi <;> fin_cases i <;>
        first | exact absurd hi (by decide) | norm_num [yExample, yExamplePoint, growthXY, growthX, growth])
    | norm_num [yExample, yExamplePoint, growthXY, growthX, growth]

end
end Maths.SixSpeciesClassification.B01PhysicalExamples
