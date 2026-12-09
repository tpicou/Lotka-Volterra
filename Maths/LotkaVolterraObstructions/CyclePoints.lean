import Maths.LotkaVolterraObstructions.CycleSet

/-! Closing the four heteroclinic images adds exactly their endpoint nodes. -/
namespace RelayChain.Cycle
open Family Set Filter Topology Metric

private theorem closure_edge_points {X : Type*} [MetricSpace X] {f : ℝ → X}
    (hc : Continuous f) {a b : X} (ha : Tendsto f atBot (𝓝 a)) (hb : Tendsto f atTop (𝓝 b))
    {x : X} (hx : x ∈ closure (range f)) : x ∈ range f ∨ x = a ∨ x = b := by
  by_cases ea : x=a
  · exact Or.inr (Or.inl ea)
  by_cases eb : x=b
  · exact Or.inr (Or.inr eb)
  have da := dist_pos.mpr ea
  have db := dist_pos.mpr eb
  obtain ⟨L,hL⟩ := eventually_atBot.mp (ha.eventually (ball_mem_nhds a (half_pos da)))
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hb.eventually (ball_mem_nhds b (half_pos db)))
  let K := (closedBall a (dist x a/2) ∪ f '' Icc L R) ∪ closedBall b (dist x b/2)
  have closed : IsClosed K := (isClosed_closedBall.union (isCompact_Icc.image hc).isClosed).union isClosed_closedBall
  have cover : range f ⊆ K := by
    rintro _ ⟨t,rfl⟩
    by_cases lo : t ≤ L
    · exact Or.inl (Or.inl (ball_subset_closedBall (hL t lo)))
    by_cases hi : R ≤ t
    · exact Or.inr (ball_subset_closedBall (hR t hi))
    · exact Or.inl (Or.inr ⟨t,⟨le_of_not_ge lo,le_of_not_ge hi⟩,rfl⟩)
  rcases closure_minimal cover closed hx with (lo | ⟨t,_,e⟩) | hi
  · exact ((half_lt_self da).not_ge lo).elim
  · exact Or.inl ⟨t,e⟩
  · exact ((half_lt_self db).not_ge hi).elim

/-- The canonical compact cycle consists of the actual images of its four
all-real connecting trajectories and their four saddle nodes. -/
theorem set_eq_edges_union_nodes (m : ℕ) :
    Cycle.set m = (⋃ k, range (edge m k)) ∪ range (point m) := by
  apply Subset.antisymm
  · intro x hx
    rw [Cycle.set,closure_iUnion_of_finite] at hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    rcases closure_edge_points (continuous_edge m k) (edge_src m k) (edge_tgt m k) hk with h|h|h
    · exact Or.inl (mem_iUnion.mpr ⟨k,h⟩)
    · exact Or.inr ⟨k,h.symm⟩
    · exact Or.inr ⟨k+1,h.symm⟩
  · rintro x (hx | ⟨k,rfl⟩)
    · obtain ⟨k,t,rfl⟩ := mem_iUnion.mp hx
      exact edge_mem m k t
    · exact node_mem m k

end RelayChain.Cycle
#print axioms RelayChain.Cycle.set_eq_edges_union_nodes
