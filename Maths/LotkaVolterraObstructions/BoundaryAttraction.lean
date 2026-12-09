import Maths.LotkaVolterraObstructions.CycleBoundaryBinding
import Maths.LotkaVolterraObstructions.NodeCapture

/-! Uniform attraction to the actual relay cycle within the coordinate boundary. -/
namespace RelayChain.Cycle
open Family Transverse Set Filter Topology

theorem relative_boundary_attraction (m : ℕ) :
    ∃ B : Set (Orthant m), IsOpen B ∧ Cycle.set m ⊆ B ∧
      ∀ O : Set (Orthant m), IsOpen O → Cycle.set m ⊆ O →
        ∀ᶠ t : ℝ in atTop, ∀ z ∈ B, (∃ i, z.val i = 0) → flow t z ∈ O :=
  relative_boundary_attraction_of_backward_exit m (NodeCapture.backward_exit_on_edge m)

theorem transverse_boundary_attraction (m : ℕ) :
    ∃ B : Set (Orthant m), IsOpen B ∧ Cycle.set m ⊆ B ∧
      ∀ O : Set (Orthant m), IsOpen O → Cycle.set m ⊆ O →
        ∀ᶠ t : ℝ in atTop, ∀ z ∈ B, transverseProduct z.val = 0 → flow t z ∈ O :=
  transverse_boundary_attraction_of_backward_exit m (NodeCapture.backward_exit_on_edge m)

end RelayChain.Cycle

#print axioms RelayChain.Cycle.relative_boundary_attraction
#print axioms RelayChain.Cycle.transverse_boundary_attraction
