import Maths.LotkaVolterraObstructions.BranchUniqueness
import Maths.LotkaVolterraObstructions.Cycle

/-! The nonnegative complete trajectories leaving a lifted node form one
geometric branch. This also identifies their forward limit without any
assumption on which outgoing face contains the trajectory. -/
namespace RelayChain.BranchUniqueness
open Family Set Filter Topology
noncomputable section
variable {m : ℕ}

private theorem translate_deriv {x : ℝ → State m} (hx : ∀ t, HasDerivAt x (field (x t)) t)
    (a t : ℝ) : HasDerivAt (fun s => x (a+s)) (field (x (a+t))) t := by
  apply hasDerivAt_pi.mpr
  intro i
  simpa [Function.comp_def] using (hasDerivAt_pi.mp (hx (a+t)) i).comp t ((hasDerivAt_id t).const_add a)

private theorem stationary_of_no_invader (k : Fin 4) {x : ℝ → State m}
    (hx : ∀ t, HasDerivAt x (field (x t)) t) (bx : Tendsto x atBot (𝓝 (node m k)))
    (hn : ∀ t, 0 ≤ x t) (noinv : ¬∃ t, 0 < x t (.inl (invader k))) :
    ∀ t, x t = node m k := by
  classical
  let z := node m k
  let s := Finset.univ.filter (fun i => z i=0)
  have zero (i : Species m) (hi : z i=0) (t : ℝ) : x t i=0 := by
    by_cases eq : i = .inl (invader k)
    · subst i
      exact le_antisymm (le_of_not_gt (fun h => noinv ⟨t,h⟩)) (hn t _)
    · exact absent_of_backward_limit m k hx bx i hi eq t
  have near : ∀ᶠ t : ℝ in atBot, ∀ i, z i/2 ≤ x t i ∧ x t i ≤ z i+1 := by
    rw [Filter.eventually_all]
    intro i
    have h := tendsto_pi_nhds.mp bx i
    have upper := h.eventually_lt_const (show z i < z i+1 by linarith)
    by_cases hi : z i=0
    · exact upper.mono fun t hu => ⟨by simp [hi,zero i hi],hu.le⟩
    · have pos : 0 < z i := lt_of_le_of_ne (node_nonnegative ..) (Ne.symm hi)
      have lower := h.eventually_const_lt (show z i/2 < z i by linarith)
      exact (lower.and upper).mono fun t hh => ⟨hh.1.le,hh.2.le⟩
  obtain ⟨T,hT⟩ := eventually_atBot.mp near
  intro t
  let a := min t T
  have past {u : ℝ} (hu : u≤0) : a+u ≤ T := by dsimp [a]; linarith [min_le_right t T]
  have h0 := NodeRigidity.node_rigid m k s
    (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩)
    (fun t => x (a+t)) (translate_deriv hx a)
    ⟨fun i => z i + 1, fun u hu => ⟨hn _,fun i => (hT _ (past hu) i).2⟩⟩
    (fun u _ i hi => zero i (Finset.mem_filter.mp hi).2 _)
    (fun u hu i => (hT _ (past hu) i).1)
  have hc : Solution (fun _ => z) := by
    intro u _
    simpa [z,node_equilibrium] using hasDerivAt_const u z
  have eqn := BoxFlow.forward_unique field (smooth_field m) (fun u _ => translate_deriv hx a u)
    hc h0 (sub_nonneg.mpr (show a≤t from min_le_left ..))
  simpa [z] using eqn

/-- In the orthant, a complete trajectory whose past limit is a cycle node is
either constant or a fixed time translate of the canonical edge to its successor. -/
theorem classify_outgoing (m : ℕ) (k : Fin 4) (x : ℝ → State m)
    (hx : ∀ t, HasDerivAt x (field (x t)) t) (hn : ∀ t, 0 ≤ x t)
    (bx : Tendsto x atBot (𝓝 (node m k))) :
    (∀ t, x t = node m k) ∨ ∃ τ : ℝ, ∀ t, x t = (Cycle.edge m k (τ+t)).val := by
  by_cases h : ∃ t, 0 < x t (.inl (invader k))
  · right
    apply outgoing_unique_of_backward_limit m k x (fun t => (Cycle.edge m k t).val) hx
      (Cycle.edge_ode m k) bx (tendsto_subtype_rng.mp (Cycle.edge_src m k)) h
    exact ⟨0, (Cycle.edge_face m k 0).2 _ (Cycle.invader_not_absent m k)⟩
  · exact Or.inl (stationary_of_no_invader k hx bx hn h)

end
end RelayChain.BranchUniqueness
#print axioms RelayChain.BranchUniqueness.classify_outgoing
