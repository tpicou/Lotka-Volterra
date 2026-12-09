import Maths.LotkaVolterraObstructions.CycleSet
import Maths.LotkaVolterraObstructions.CyclePropagation
import Maths.LotkaVolterraObstructions.NodeDynamics

/-! Apply the facet propagation to the four chosen relay edges. The sole
local input of this module is identification of a backward-confined exit
with a point on the corresponding chosen edge. -/
namespace RelayChain.Cycle
open Family CyclePropagation NodeCapture Transverse Set Filter Topology

/-- The radius property for exits of complete trajectories. -/
def IdentifiedExits (m : ℕ) : Prop :=
  ∀ k : Fin 4, ∃ ρ > (0:ℝ), ∀ r, 0 < r → r ≤ ρ → ∀ x : ℝ → Orthant m,
    (∀ t, HasDerivAt (fun s => (x s).val) (field (x t).val) t) →
    (∀ t ≤ 0, dist (x t) (point m k) ≤ r) → dist (x 0) (point m k) = r →
    ∃ a, x 0 = edge m k a

/-- One common neighborhood is uniformly attracted on every coordinate face. -/
theorem relative_boundary_attraction_of_backward_exit (m : ℕ) (identified : IdentifiedExits m) :
    ∃ B : Set (Orthant m), IsOpen B ∧ Cycle.set m ⊆ B ∧
      ∀ O : Set (Orthant m), IsOpen O → Cycle.set m ⊆ O →
        ∀ᶠ t : ℝ in atTop, ∀ z ∈ B, (∃ i, z.val i = 0) → flow t z ∈ O := by
  apply relative_boundary_of_node_control (point m) (edge m) (fun _ => rfl)
    (continuous_edge m) (edge_src m) (edge_tgt m) (edge_translate m) (compact_set m)
    (terminal_stable_and_attracts m) (forward_trapped_converges m)
  intro k
  obtain ⟨ρ,hρ,branch⟩ := identified k
  refine ⟨ρ,hρ,?_⟩
  intro r hr hrρ W hW hed
  obtain ⟨V,hV,hpV,hoptions⟩ := stays_or_exit_captured (m:=m) k hr W hW (by
    intro x hd past touch
    obtain ⟨a,ha⟩ := branch r hr hrρ x hd past touch
    exact ha ▸ hed a)
  refine ⟨V,hV,hpV,?_⟩
  intro z hz
  rcases hoptions z hz with h | ⟨T,hT,hpre,_,hend⟩
  · exact Or.inl h
  · exact Or.inr ⟨T,hT,hpre,hend⟩

/-- The zero transverse-product set is contained in the coordinate boundary. -/
theorem transverse_boundary_attraction_of_backward_exit (m : ℕ) (identified : IdentifiedExits m) :
    ∃ B : Set (Orthant m), IsOpen B ∧ Cycle.set m ⊆ B ∧
      ∀ O : Set (Orthant m), IsOpen O → Cycle.set m ⊆ O →
        ∀ᶠ t : ℝ in atTop, ∀ z ∈ B, transverseProduct z.val = 0 → flow t z ∈ O := by
  obtain ⟨B,hB,hG,good⟩ := relative_boundary_attraction_of_backward_exit m identified
  refine ⟨B,hB,hG,fun O hO hGO => ?_⟩
  filter_upwards [good O hO hGO] with t ht
  exact fun z hz zero => ht z hz (zero_coord_of_product_zero _ zero)

end RelayChain.Cycle

#print axioms RelayChain.Cycle.transverse_boundary_attraction_of_backward_exit
