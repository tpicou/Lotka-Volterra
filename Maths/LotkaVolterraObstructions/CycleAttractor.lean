import Maths.LotkaVolterraObstructions.BoundaryAttraction
import Maths.LotkaVolterraObstructions.CycleTransfer
import Maths.LotkaVolterraObstructions.CyclePoints

/-! Asymptotic stability and the strictly positive basin for every relay length. -/
namespace RelayChain.Cycle
open Family Set Filter Topology

/-- For each relay length, the four heteroclinic orbits and their endpoints
form a Lyapunov-stable compact attractor in the nonnegative orthant. -/
theorem asymptotically_stable (m : ℕ) : AsymptoticallyStable m :=
  stable_of_boundary m (transverse_boundary_attraction m)

/-- A nonempty open set of initial states has strictly positive populations at
every finite forward time and distance to the four-orbit cycle tending to zero. -/
theorem open_positive_trajectories_approach_cycle (m : ℕ) :
    ∃ V : Set (Orthant m), IsOpen V ∧ V.Nonempty ∧
      (∀ z ∈ V, ∀ t : ℝ, 0 ≤ t → ∀ i, 0 < (flow t z).val i) ∧
      (∀ z ∈ V, Tendsto (fun t : ℝ => Metric.infDist (flow t z) (Cycle.set m)) atTop (𝓝 0)) :=
  positive_basin_of_stable m (asymptotically_stable m)

end RelayChain.Cycle
