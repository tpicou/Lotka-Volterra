import Maths.LotkaVolterraObstructions.NodeDynamics
import Maths.LotkaVolterraObstructions.Cycle
import Maths.LotkaVolterraObstructions.BranchUniqueness

namespace RelayChain.NodeCapture
open Family Set Filter Topology Metric
noncomputable section

/-- All past-confined complete exits from a sufficiently small sphere land on
the same canonical outgoing orbit, up to translation of real time. -/
theorem backward_exit_on_edge (m : ℕ) (k : Fin 4) :
    ∃ ρ > (0:ℝ), ∀ r, 0 < r → r ≤ ρ → ∀ x : ℝ → Orthant m,
      (∀ t, HasDerivAt (fun s => (x s).val) (field (x t).val) t) →
      (∀ t ≤ 0, dist (x t) (Cycle.point m k) ≤ r) →
      dist (x 0) (Cycle.point m k) = r → ∃ a, x 0 = Cycle.edge m k a := by
  obtain ⟨ρ,hρ,data⟩ := backward_exit_data m k
  refine ⟨ρ,hρ,?_⟩
  intro r hr hrho x ode trapped hit
  obtain ⟨past,pos,_⟩ := data r hr hrho x (entire_evolution ode) trapped hit
  obtain ⟨s,eqn⟩ := BranchUniqueness.outgoing_unique_of_backward_limit m k
    (fun t => (x t).val) (fun t => (Cycle.edge m k t).val) ode (Cycle.edge_ode m k)
    (continuous_subtype_val.continuousAt.tendsto.comp past)
    (continuous_subtype_val.continuousAt.tendsto.comp (Cycle.edge_src m k)) ⟨0,pos 0⟩
    ⟨0,(Cycle.edge_face m k 0).2 _ (Cycle.invader_not_absent m k)⟩
  exact ⟨s,Subtype.ext (by simpa using eqn 0)⟩

end
end RelayChain.NodeCapture
#print axioms RelayChain.NodeCapture.backward_exit_on_edge
