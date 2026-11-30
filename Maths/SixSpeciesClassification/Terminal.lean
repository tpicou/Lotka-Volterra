import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Maths.SixSpeciesClassification.NewWitnesses

/-! Exact coordinate planes, boundary graph and contraction inequalities for a terminal component. -/
namespace Maths.SixSpeciesClassification.Terminal

abbrev Species := Fin 6
abbrev Plane := Fin 64
abbrev Table := Array (Array ℤ)
private def species := List.finRange 6
private def members (s : Nat) := species.filter (fun i => s.testBit i.val)

/-- A table entry is the numerator of a resident density or a missing growth rate.
Each row has one positive integer denominator. -/
structure Data where
  interaction : Species → Species → ℤ
  intrinsic : Species → ℤ
  weights : Species → ℤ
  denominator : Array ℤ
  plane : Table
  component : List Nat
  walk : List Nat
  facetOrder : Species → List Nat

def value (w : Data) (s : Nat) (i : Species) : ℤ := (w.plane[s]!)[i.val]!
def density (w : Data) (s : Nat) (i : Species) : ℤ :=
  if s.testBit i.val then value w s i else 0
def rate (w : Data) (s : Nat) (i : Species) : ℤ :=
  if s.testBit i.val then 0 else value w s i

/-- Row expansion along the first row, in the inherited ordering of the selected columns. -/
private def det (A : Species → Species → ℤ) : List Species → List Species → ℤ
  | [], _ => 1
  | i::is, js => (js.zipIdx.map (fun (j,k) =>
      let a := A i j
      if a == 0 then 0 else (if k % 2 == 0 then a else -a) * det A is (js.erase j))).sum

/-- Coefficient of degree (number of residents minus k) in the characteristic
polynomial of the resident Jacobian multiplied by its positive denominator. -/
def residentCharCoefficient (w : Data) (s k : Nat) : ℤ :=
  let J := fun i j => -(density w s i * w.interaction i j)
  let subsets := (List.range 64).filter (fun z => (z &&& s) == z && (members z).length == k)
  (subsets.map (fun z => det J (members z) (members z))).sum

/-- Two monic quadratic factors with nonnegative coefficients satisfy the
second Hurwitz inequality for their monic quartic product. -/
theorem quartic_second_nonneg (u v w d : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hd : 0 ≤ d) :
    0 ≤ (u+w)*(v+d+u*w) - (u*d+w*v) := by
  nlinarith [mul_nonneg hu hv, mul_nonneg hw hd, mul_nonneg (mul_nonneg hu hw) (add_nonneg hu hw)]

/-- The denominator equals the positive principal determinant of minus the
interaction matrix. Multiplying every resident equation and missing growth
equation by this denominator yields an exact integer identity. -/
def Arithmetic (w : Data) : Prop :=
  (w.denominator.size = 64 ∧ w.plane.size = 64) ∧
  (∀ s : Plane, (w.plane[s.val]!).size = 6 ∧ 0 < w.denominator[s.val]! ∧
    w.denominator[s.val]! = det (fun i j => -w.interaction i j) (members s.val) (members s.val)) ∧
  (∀ (s : Plane) (i : Species),
    w.denominator[s.val]! * w.intrinsic i +
      (species.map (fun j => w.interaction i j * density w s.val j)).sum = rate w s.val i) ∧
  (∀ i, 0 < density w 63 i ∧ 0 < w.weights i)

instance (w : Data) : Decidable (Arithmetic w) := by unfold Arithmetic; infer_instance

def feasible (w : Data) (s : Nat) : Bool :=
  (members s).all (fun i => 0 < value w s i)

/-- The boundary graph uses strict gains, weak losses, and a proper carrier. -/
def edge (w : Data) (s t : Nat) : Bool :=
  s != t && (s ||| t) < 63 && species.all (fun i =>
    (s.testBit i.val || !t.testBit i.val || 0 < rate w s i) &&
    (t.testBit i.val || !s.testBit i.val || rate w t i ≤ 0))

def feasibleBoundary (w : Data) := (List.range 63).filter (feasible w)

/-- Each displayed facet order contains all feasible supports in that facet,
and each possible graph arrow there increases its index. -/
def RankedFacets (w : Data) : Prop := ∀ i : Species,
  let vertices := (feasibleBoundary w).filter (fun s => !s.testBit i.val)
  let order := w.facetOrder i
  (vertices.all order.contains && order.all vertices.contains &&
    vertices.all (fun s => vertices.all (fun t => !edge w s t || order.idxOf s < order.idxOf t))) = true

instance (w : Data) : Decidable (RankedFacets w) := by unfold RankedFacets; infer_instance

/-- The closed walk visits the whole component. No edge leaves it for any
other feasible proper support. Its mean growth is strictly negative at each
node for the same positive vector of weights. -/
def ContractingTerminal (w : Data) : Prop :=
  w.walk ≠ [] ∧ w.walk.head? = w.walk.getLast? ∧
  (w.component.all (fun s => (feasibleBoundary w).contains s && w.walk.contains s) &&
   w.walk.all w.component.contains &&
   (w.walk.zip w.walk.tail).all (fun (s,t) => edge w s t) &&
   w.component.all (fun s => (feasibleBoundary w).all (fun t => !edge w s t || w.component.contains t)) &&
   w.component.all (fun s => (species.map (fun i => w.weights i * rate w s i)).sum < 0)) = true

instance (w : Data) : Decidable (ContractingTerminal w) := by unfold ContractingTerminal; infer_instance

end Maths.SixSpeciesClassification.Terminal
