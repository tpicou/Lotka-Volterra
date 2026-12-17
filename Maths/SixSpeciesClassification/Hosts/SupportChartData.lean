import Maths.SixSpeciesClassification.FaceWeightedBoundary
import Maths.SixSpeciesClassification.ProfileACompactFlow

/-! Support charts for a contracting return in a six-species Lotka–Volterra system. -/
namespace SupportCharts
open Maths.Counterexample Maths.SixSpeciesClassification ResidentMeanBridge
abbrev Species := Fin 6
abbrev Mask := Fin 64
def members (s : Mask) : Finset Species := Finset.univ.filter fun i => s.val.testBit i.val
theorem members_surjective : ∀ S : Finset Species, ∃ s : Mask, members s = S := by decide +kernel

structure Layout (n k : ℕ) where
  active : Fin (n+1) → Species
  node : Fin (k+1) → Mask

variable {n k : ℕ}
def Layout.Rich (L : Layout n k) (S : Finset Species) : Prop := ∃ j, members (L.node j) ⊆ S
instance (L : Layout n k) (S : Finset Species) : Decidable (L.Rich S) := by
  unfold Layout.Rich
  infer_instance

def Feasible (x : State) (s : Mask) : Prop := ∀ i ∈ members s, 0 < x i

/-- One tabulated resident mean per support. The two expanding monomials may agree on a facet. -/
structure Witness (L : Layout n k) where
  A : Interaction
  r : State
  w : Species → ℕ
  powers : Fin (n+1) → Fin 2 → Species → ℕ
  face : Mask → State
  rank : Species → ℕ
  ranked : DissipativeBounds.PositiveRanked A rank
  diagonal : ∀ i, A i i < 0
  weights : ∀ i, 0 < w i ↔ ∃ f, L.active f = i
  start : ∃ j, L.active 0 ∉ members (L.node j)
  chart : ∀ f s, L.active f ∉ members s →
    (L.Rich (members s) ↔ ∃ b, ∀ i, 0 < powers f b i → i ∈ members s)
  uniqueFace : ∀ {s : Mask} {x : State},
    (∀ i ∈ members s, affineGrowth A r x i = 0) → (∀ i ∉ members s, x i = 0) → x = face s
  expansion : ∀ f b s, L.active f ∉ members s → Feasible (face s) s → ¬ L.Rich (members s) →
    1 ≤ ∑ i, (powers f b i : ℝ) * affineGrowth A r (face s) i
  contraction : ∀ s, Feasible (face s) s → members s ≠ Finset.univ → L.Rich (members s) →
    (∑ i, (w i : ℝ) * affineGrowth A r (face s) i) ≤ -1

end SupportCharts
