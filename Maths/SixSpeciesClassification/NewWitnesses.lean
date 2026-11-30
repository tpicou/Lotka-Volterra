import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Rat.Defs

/-! Rational node, invasion and characteristic inequalities for N1 and N2. -/

namespace Maths.SixSpeciesClassification.NewWitnesses
open scoped BigOperators

abbrev Species := Fin 6
abbrev Node := Fin 5
abbrev State := Species → ℚ

structure Data where
  interaction : Species → Species → ℚ
  intrinsic : State
  interior : State
  node : Node → State
  invader : Node → Species
  weight : Node → ℚ

def growth (w : Data) (x : State) (i : Species) : ℚ :=
  w.intrinsic i + ∑ j, w.interaction i j * x j

def characteristic (w : Data) (k l : Node) : ℚ := growth w (w.node k) (w.invader l)

/-- Each row corresponds to a feasible equilibrium with a unique invader.
The survivor sets of consecutive rows form a proper union, each target is
strictly saturated on that union, and the weighted characteristic rows
are strictly negative. Node indices advance cyclically in Fin 5. -/
def Valid (w : Data) : Prop :=
  (∀ i, 0 < w.interior i ∧ growth w w.interior i = 0) ∧
  (∀ k i, 0 ≤ w.node k i ∧ w.node k i * growth w (w.node k) i = 0) ∧
  (∀ k, w.node k (w.invader k) = 0 ∧ 0 < w.node (k+1) (w.invader k) ∧
    0 < growth w (w.node k) (w.invader k)) ∧
  (∀ k i, w.node k i = 0 → i ≠ w.invader k →
    w.node (k+1) i = 0 ∧ growth w (w.node k) i < 0) ∧
  (∀ k i, 0 < w.node k i → w.node (k+1) i = 0 → growth w (w.node (k+1)) i < 0) ∧
  (∀ k, ∃ i, w.node k i = 0 ∧ w.node (k+1) i = 0) ∧
  (∀ k l, w.invader k = w.invader l → k = l) ∧
  (∀ i, (∃ k, w.node k i = 0) → ∃ k, w.invader k = i) ∧
  (∀ k, 0 < w.weight k ∧ (∑ l, characteristic w k l * w.weight l) < 0)

instance (w : Data) : Decidable (Valid w) := by unfold Valid; infer_instance

def n1 : Data where
  interaction := ![![-1, 0, 0, 16, 32, 0],
    ![0, -1, 32, 0, 0, 16],
    ![0, -16, -1, 0, 0, 0],
    ![-32, 0, 0, -1, 0, 0],
    ![-16, 0, 0, 0, -1, 8],
    ![0, 0, 16, 0, -64, -1]]
  intrinsic := ![-1339, -1678, 174, 1693, 455, 797]
  interior := ![(7164264053/139466753), (1267302146/139466753), (3990380686/139466753), (6860763133/139466753), (2629313631/139466753), (6725020733/139466753)]
  node := ![![(2861/57), (3890/513), (27022/513), (4949/57), 0, 0],
    ![(2861/57), 11074, 0, (4949/57), 0, 797],
    ![(13427829/263681), 0, 0, (16721405/263681), (3092319/263681), (12245341/263681)],
    ![(244389/1025), 0, 174, 0, (50527/1025), (436797/1025)],
    ![(1469/57), (3890/513), (27022/513), 0, (2431/57), 0]]
  invader := ![5, 4, 2, 1, 3]
  weight := ![13, 100, 4, 1, 5]

def n2 : Data where
  interaction := ![![-1, 0, 0, 0, 0, 4],
    ![0, -1, 64, 0, 32, 0],
    ![0, 0, -1, 8, 2, 0],
    ![0, 0, -64, -1, 0, 32],
    ![0, -16, 0, 0, -1, 0],
    ![-32, 0, 0, -32, 0, -1]]
  intrinsic := ![-77, -1749, -176, -275, 728, 1177]
  interior := ![23, 43, 8, 13, 40, 25]
  node := ![![(890263/67201), 0, (445368/67201), (1534093/67201), 0, (1516185/67201)],
    ![(4631/129), 0, 1280, 0, 728, (3641/129)],
    ![(4631/129), (21547/513), 0, 0, (28712/513), (3641/129)],
    ![0, (21547/513), 0, (37389/1025), (28712/513), (9977/1025)],
    ![0, (4909355/1537), (118712/1537), (48653/1537), 0, (252153/1537)]]
  invader := ![4, 1, 3, 2, 0]
  weight := ![16, 10, 13, 132, 1000]

theorem n1_valid : Valid n1 := by decide +kernel
theorem n2_valid : Valid n2 := by decide +kernel

end Maths.SixSpeciesClassification.NewWitnesses
