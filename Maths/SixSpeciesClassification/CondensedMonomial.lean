import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Finite sums of products in the nonnegative entry magnitudes.
The variable numbered `6*i+j` corresponds to matrix position `(i,j)`. -/
namespace Maths.SixSpeciesClassification.CondensedReturns
noncomputable section

abbrev Mon := List Nat
abbrev Poly := List Mon

def mon (x : Nat → ℝ) (m : Mon) : ℝ := (m.map x).prod

def ev (x : Nat → ℝ) (p : Poly) : ℝ := (p.map (mon x)).sum

def value (x : Nat → ℝ) (f : List Poly) : ℝ := (f.map (ev x)).prod

end
end Maths.SixSpeciesClassification.CondensedReturns
