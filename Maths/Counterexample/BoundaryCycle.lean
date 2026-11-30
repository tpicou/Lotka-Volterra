import Maths.Counterexample.BoundaryChain
import Maths.Counterexample.ExitCapture

/-! Asymptotic attraction of the concrete heteroclinic cycle on the boundary.
On each coordinate facet, at least one node is a terminal sink or lies off
that facet. Finite-time continuity and capture at the outgoing branch
propagate its open neighborhood backwards around the four edges. -/

namespace Maths.Counterexample

open Set Filter Topology

private theorem edge_in_cycle (k : Fin 4) (a : ℝ) : witnessEdge k a ∈ cycleSet witnessEdge :=
  subset_closure (mem_iUnion.mpr ⟨k, a, rfl⟩)

private theorem node_in_cycle (k : Fin 4) : nodeInPhase k ∈ cycleSet witnessEdge :=
  isClosed_closure.mem_of_tendsto (witness_is_boundary_cycle.2.2.1 k)
    (.of_forall (edge_in_cycle k))

private theorem cycle_subset_open {U : Set Orthant} (hU : IsOpen U)
    (hn : ∀ k, nodeInPhase k ∈ U) (he : ∀ k a, witnessEdge k a ∈ U) :
    cycleSet witnessEdge ⊆ U := by
  let : LocallyCompactSpace Orthant :=
    (show IsClosed {z : State | ∀ i, 0 ≤ z i} by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).locallyCompactSpace
  rw [cycleSet, closure_iUnion_of_finite]
  apply iUnion_subset
  intro k
  obtain ⟨A,hA,hpA,hAU⟩ := exists_compact_subset hU (hn k)
  obtain ⟨B,hB,hpB,hBU⟩ := exists_compact_subset hU (hn (k+1))
  obtain ⟨l, hl⟩ := eventually_atBot.mp
    ((witness_is_boundary_cycle.2.2.1 k).eventually (isOpen_interior.mem_nhds hpA))
  obtain ⟨r, hr⟩ := eventually_atTop.mp
    ((witness_is_boundary_cycle.2.2.2 k).eventually (isOpen_interior.mem_nhds hpB))
  let M := witnessEdge k '' Icc l r
  have hM : IsCompact M := isCompact_Icc.image (continuous_witnessEdge k)
  have hc : IsClosed ((A ∪ M) ∪ B) := ((hA.union hM).union hB).isClosed
  apply (closure_minimal (t := (A ∪ M) ∪ B) _ hc).trans
  · apply union_subset (union_subset hAU _) hBU
    rintro _ ⟨s, _, rfl⟩
    exact he k s
  · rintro _ ⟨s,rfl⟩
    by_cases ha : s ≤ l
    · exact Or.inl (Or.inl (interior_subset (hl s ha)))
    by_cases hb : r ≤ s
    · exact Or.inr (interior_subset (hr s hb))
    exact Or.inl (Or.inr ⟨s, ⟨le_of_not_ge ha, le_of_not_ge hb⟩, rfl⟩)

private theorem upstream_basin (k : Fin 4) (i : Fin 6) {O : Set Orthant}
    (hO : IsOpen O) (hGO : cycleSet witnessEdge ⊆ O)
    (hdown : nodeInPhase (k+1) ∈ faceBasin i (cycleSet witnessEdge) O) :
    nodeInPhase k ∈ faceBasin i (cycleSet witnessEdge) O := by
  let W := faceBasin i (cycleSet witnessEdge) O
  have hed (a : ℝ) : witnessEdge k a ∈ W :=
    edge_mem_faceBasin i hO (fun s => hGO (edge_in_cycle k s)) (witnessEdge_translate k)
      (witness_is_boundary_cycle.2.2.2 k) hdown a
  obtain ⟨ρ, hρ, branch⟩ := backward_exit_on_edge k
  obtain ⟨U,hU,hpU,hstay⟩ := forward_trapped_converges k
  obtain ⟨u, hu, hu'⟩ := Metric.isOpen_iff.mp hU _ hpU
  obtain ⟨v, hv, hv'⟩ := Metric.isOpen_iff.mp hO _ (hGO (node_in_cycle k))
  let r := min ρ (min (u/2) (v/2))
  have hr : 0 < r := lt_min hρ (lt_min (by positivity) (by positivity))
  have hru : r < u :=
    lt_of_le_of_lt ((min_le_right ..).trans (min_le_left ..)) (by linarith : u/2 < u)
  have hrv : r < v :=
    lt_of_le_of_lt ((min_le_right ..).trans (min_le_right ..)) (by linarith : v/2 < v)
  obtain ⟨V,hV,hpV,hexit⟩ := stays_or_exit_captured k hr W isOpen_interior (by
    intro x hODE hpre hdist
    obtain ⟨a, ha⟩ := branch r hr (min_le_left ..) x hODE hpre hdist
    rw [ha]
    exact hed a)
  apply captured_node_mem_faceBasin i (node_in_cycle k) hV (hpV _ rfl)
  intro z hz _
  rcases hexit z hz with hbounded | ⟨T,hT,hpre,_,hend⟩
  · refine Or.inl ⟨fun t ht => hv' ((hbounded t ht).trans_lt hrv), ?_⟩
    exact tendsto_subtype_rng.mpr (hstay z (fun t ht => hu' ((hbounded t ht).trans_lt hru)))
  · exact Or.inr ⟨T,hT,fun s hs => hv' ((hpre s hs).trans_lt hrv),hend⟩

private theorem all_four {P : Fin 4 → Prop} (step : ∀ k, P (k+1) → P k)
    (start : ∃ k, P k) : ∀ k, P k := by
  obtain ⟨a, ha⟩ := start
  intro b
  fin_cases b <;> fin_cases a <;> first
    | exact ha
    | exact step _ ha
    | exact step _ (step _ ha)
    | exact step _ (step _ (step _ ha))

/-- The four explicitly constructed heteroclinic connections in the concrete
six-species system uniformly attract nearby boundary points. -/
theorem witness_boundary_attracts :
    RelativeBoundaryAttraction (fun z t => orthantFlow t z) (cycleSet witnessEdge) := by
  apply relative_boundary_of_faceBasins witness_cycle_compact
  intro O hO hGO i
  let P := fun k => nodeInPhase k ∈ faceBasin i (cycleSet witnessEdge) O
  have hstart : ∃ k : Fin 4, P k := by
    have hb : (∃ k : Fin 4, i = invader k) ∨ (cycleNode 0 i ≠ 0) := by
      fin_cases i
      · right; norm_num [cycleNode]
      · left; exact ⟨1,rfl⟩
      · left; exact ⟨3,rfl⟩
      · left; exact ⟨0,rfl⟩
      · left; exact ⟨2,rfl⟩
      · right; norm_num [cycleNode]
    rcases hb with ⟨k, hi⟩ | h
    · refine ⟨k, ?_⟩
      dsimp only [P]
      rw [hi]
      exact terminal_mem_faceBasin k hO hGO (node_in_cycle k)
    · exact ⟨0, outside_mem_faceBasin i _ _ h⟩
  have hnodes : ∀ k, P k := all_four (fun k => upstream_basin k i hO hGO) hstart
  apply cycle_subset_open isOpen_interior hnodes
  intro k a
  exact edge_mem_faceBasin i hO (fun s => hGO (edge_in_cycle k s))
    (witnessEdge_translate k) (witness_is_boundary_cycle.2.2.2 k) (hnodes (k+1)) a

end Maths.Counterexample
