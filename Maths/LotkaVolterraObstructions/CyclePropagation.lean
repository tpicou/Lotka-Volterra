import Maths.LotkaVolterraObstructions.BoundaryFacet
import Maths.LotkaVolterraObstructions.Transverse

/-! Relative attraction for the four-edge cycle. The local hypotheses describe
behavior at individual nodes; all propagation and the uniform attraction
time on whole coordinate faces are derived here. Based on
Maths/Counterexample/BoundaryCycle.lean at 7260b21. -/
namespace RelayChain.CyclePropagation
open Family BoundaryFacet Transverse Set Filter Topology
noncomputable section
variable {m : ℕ}

/-- Stability and attraction when the outgoing invader is absent. -/
def Terminal (p : Orthant m) (i : Species m) : Prop :=
  (∀ ε > (0:ℝ), ∃ U : Set (Orthant m), IsOpen U ∧ p ∈ U ∧
    ∀ z ∈ U, z.val i = 0 → ∀ t ≥ 0, dist (flow t z) p < ε) ∧
  (∃ U : Set (Orthant m), IsOpen U ∧ p ∈ U ∧
    ∀ z ∈ U, z.val i = 0 → Tendsto (fun t => flow t z) atTop (𝓝 p))

/-- Forward orbits remaining sufficiently close converge to the node. -/
def Trapped (p : Orthant m) : Prop :=
  ∃ U : Set (Orthant m), IsOpen U ∧ p ∈ U ∧
    ∀ z, (∀ t ≥ 0, flow t z ∈ U) → Tendsto (fun t => flow t z) atTop (𝓝 p)

/-- Orbits starting near a node either stay near it or exit via any open
neighborhood of its outgoing complete edge. -/
def Capture (p : Orthant m) (e : ℝ → Orthant m) : Prop :=
  ∃ ρ > (0:ℝ), ∀ r, 0 < r → r ≤ ρ → ∀ W : Set (Orthant m), IsOpen W →
    (∀ a, e a ∈ W) → ∃ V : Set (Orthant m), IsOpen V ∧ p ∈ V ∧ ∀ z ∈ V,
      (∀ t ≥ 0, dist (flow t z) p ≤ r) ∨
      ∃ T ≥ (0:ℝ), (∀ s ∈ Icc 0 T, dist (flow s z) p ≤ r) ∧ flow T z ∈ W

private theorem closure_subset_open (p : Fin 4 → Orthant m) (edge : Fin 4 → ℝ → Orthant m)
    (hc : ∀ k, Continuous (edge k))
    (hsrc : ∀ k, Tendsto (edge k) atBot (𝓝 (p k)))
    (htgt : ∀ k, Tendsto (edge k) atTop (𝓝 (p (k+1))))
    {U : Set (Orthant m)} (hU : IsOpen U) (hn : ∀ k, p k ∈ U) (he : ∀ k a, edge k a ∈ U) :
    closure (⋃ k, range (edge k)) ⊆ U := by
  let : LocallyCompactSpace (Orthant m) := (isClosed_Ici (a := (0 : State m))).locallyCompactSpace
  rw [closure_iUnion_of_finite]
  apply iUnion_subset
  intro k
  obtain ⟨A,hA,hpA,hAU⟩ := exists_compact_subset hU (hn k)
  obtain ⟨B,hB,hpB,hBU⟩ := exists_compact_subset hU (hn (k+1))
  obtain ⟨l, hl⟩ := eventually_atBot.mp ((hsrc k).eventually (isOpen_interior.mem_nhds hpA))
  obtain ⟨r, hr⟩ := eventually_atTop.mp ((htgt k).eventually (isOpen_interior.mem_nhds hpB))
  let M := edge k '' Icc l r
  have hM : IsCompact M := isCompact_Icc.image (hc k)
  apply (closure_minimal (t := (A ∪ M) ∪ B) _ ((hA.union hM).union hB).isClosed).trans
  · apply union_subset (union_subset hAU _) hBU
    rintro _ ⟨s, _, rfl⟩
    exact he k s
  · rintro _ ⟨s,rfl⟩
    by_cases ha : s ≤ l
    · exact Or.inl (Or.inl (interior_subset (hl s ha)))
    by_cases hb : r ≤ s
    · exact Or.inr (interior_subset (hr s hb))
    exact Or.inl (Or.inr ⟨s, ⟨le_of_not_ge ha, le_of_not_ge hb⟩, rfl⟩)

private theorem upstream (i : Species m) (p : Orthant m) (edge : ℝ → Orthant m)
    {G O : Set (Orthant m)} (hO : IsOpen O) (hGO : G ⊆ O) (hp : p ∈ G)
    (hed : ∀ a, edge a ∈ faceBasin i G O)
    (trapped : Trapped p) (capture : Capture p edge) : p ∈ faceBasin i G O := by
  obtain ⟨ρ,hρ,branch⟩ := capture
  obtain ⟨U,hU,hpU,hstay⟩ := trapped
  obtain ⟨u, hu, hu'⟩ := Metric.isOpen_iff.mp hU _ hpU
  obtain ⟨v, hv, hv'⟩ := Metric.isOpen_iff.mp hO _ (hGO hp)
  let r := min ρ (min (u/2) (v/2))
  have hr : 0 < r := lt_min hρ (lt_min (by positivity) (by positivity))
  have hru : r < u :=
    lt_of_le_of_lt ((min_le_right ..).trans (min_le_left ..)) (by linarith : u/2 < u)
  have hrv : r < v :=
    lt_of_le_of_lt ((min_le_right ..).trans (min_le_right ..)) (by linarith : v/2 < v)
  obtain ⟨V,hV,hpV,he⟩ := branch r hr (min_le_left ..) (faceBasin i G O) isOpen_interior hed
  apply captured_node_mem_faceBasin i hp hV hpV
  intro z hz _
  rcases he z hz with hbounded | ⟨T,hT,hpre,hend⟩
  · refine Or.inl ⟨fun t ht => hv' ((hbounded t ht).trans_lt hrv), ?_⟩
    exact hstay z (fun t ht => hu' ((hbounded t ht).trans_lt hru))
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

/-- Uniform relative attraction on the entire coordinate boundary follows from
local trapping, terminal stability, and outgoing capture at the actual nodes. -/
theorem relative_boundary_of_node_control
    (p : Fin 4 → Orthant m) (edge : Fin 4 → ℝ → Orthant m)
    (hp : ∀ k, (p k).val = node m k) (hc : ∀ k, Continuous (edge k))
    (hsrc : ∀ k, Tendsto (edge k) atBot (𝓝 (p k)))
    (htgt : ∀ k, Tendsto (edge k) atTop (𝓝 (p (k+1))))
    (he : ∀ k a t, 0 ≤ t → edge k (a+t) = flow t (edge k a))
    (compact : IsCompact (closure (⋃ k, range (edge k))))
    (terminal : ∀ k, Terminal (p k) (.inl (invader k))) (trapped : ∀ k, Trapped (p k))
    (capture : ∀ k, Capture (p k) (edge k)) :
    ∃ B : Set (Orthant m), IsOpen B ∧ closure (⋃ k, range (edge k)) ⊆ B ∧
      ∀ O : Set (Orthant m), IsOpen O → closure (⋃ k, range (edge k)) ⊆ O →
        ∀ᶠ t : ℝ in atTop, ∀ z ∈ B, (∃ i, z.val i = 0) → flow t z ∈ O := by
  let G := closure (⋃ k, range (edge k))
  have edgeG (k : Fin 4) (a : ℝ) : edge k a ∈ G := subset_closure (mem_iUnion.mpr ⟨k,a,rfl⟩)
  have nodeG (k : Fin 4) : p k ∈ G :=
    isClosed_closure.mem_of_tendsto (hsrc k) (.of_forall (edgeG k))
  apply relative_boundary_of_faceBasins compact
  intro O hO hGO i
  let P := fun k => p k ∈ faceBasin i G O
  have hb : (∃ k : Fin 4, i = .inl (invader k)) ∨ node m 0 i ≠ 0 := by
    cases i with
    | inr j => exact Or.inr (node_relay_pos m 0 j).ne'
    | inl j =>
      fin_cases j
      · right; norm_num [node,lift,nodeCore]
      · left; exact ⟨1,rfl⟩
      · left; exact ⟨3,rfl⟩
      · left; exact ⟨0,rfl⟩
      · left; exact ⟨2,rfl⟩
  have start : ∃ k : Fin 4, P k := by
    rcases hb with ⟨k,rfl⟩ | h
    · exact ⟨k,terminal_mem_faceBasin _ hO hGO (nodeG k) (terminal k).1 (terminal k).2⟩
    · exact ⟨0,outside_mem_faceBasin _ _ _ (by rw [hp]; exact h)⟩
  have edges (k : Fin 4) (ht : P (k+1)) (a : ℝ) : edge k a ∈ faceBasin i G O :=
    edge_mem_faceBasin i hO (fun s => hGO (edgeG k s))
      (fun s t ht' => by rw [← he k s t ht',add_comm]) (htgt k) ht a
  have nodes : ∀ k, P k := all_four
    (fun k ht => upstream i (p k) (edge k) hO hGO (nodeG k) (edges k ht) (trapped k) (capture k)) start
  exact closure_subset_open p edge hc hsrc htgt isOpen_interior nodes (fun k => edges k (nodes (k+1)))

theorem zero_coord_of_product_zero (x : State m) (h : transverseProduct x = 0) : ∃ i, x i = 0 := by
  by_contra! hn
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hn (.inl 3)))
    (pow_ne_zero _ (hn (.inl 1)))) (pow_ne_zero _ (hn (.inl 4)))) (pow_ne_zero _ (hn (.inl 2)))) h

end
end RelayChain.CyclePropagation

#print axioms RelayChain.CyclePropagation.relative_boundary_of_node_control
