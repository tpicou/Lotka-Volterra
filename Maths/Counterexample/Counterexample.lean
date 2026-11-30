import Maths.Counterexample.BoundaryCycle

/-! Permanence and qualitative permanence in the sense used in the question.
The lower and upper limit bounds are expressed by their eventual epsilon
inequalities, so that they also apply to trajectories with unbounded coordinates. -/
namespace Maths.Counterexample
open Set Filter Topology
noncomputable section

abbrev Interaction := Fin 6 → Fin 6 → ℝ

def realWitness : Interaction := fun i j => witnessA i j

def perCapita (B : Interaction) (r z : State) (i : Fin 6) := r i + ∑ j, B i j * z j

def Permanent (B : Interaction) (r : State) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ → State, (∀ i, 0 < x 0 i) →
    (∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun s => x s i) (x t i * perCapita B r (x t) i) t) →
    ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop,
      δ-ε ≤ x t i ∧ x t i ≤ 1/δ+ε

def QualitativelyPermanent (A : Interaction) : Prop :=
  ∀ (B : Interaction), (∀ i j,
    (B i j < 0 ↔ A i j < 0) ∧ (0 < B i j ↔ 0 < A i j)) →
    ∀ r : State, (∃ z : State, (∀ i, 0 < z i) ∧ ∀ i, perCapita B r z i = 0) → Permanent B r

theorem perCapita_witness (z : State) (i : Fin 6) : perCapita realWitness intrinsic z i = growth z i :=
  (growth_matrix z i).symm

/-- A single positive initial condition with arbitrarily late small species
densities contradicts the published, uniform limiting definition of permanence. -/
theorem nonpermanence_of_orbit {x : Orthant} (hx : ∀ i, 0 < x.val i)
    (hdip : ∀ d : ℝ, 0 < d → ∀ L : ℝ, ∃ t, L ≤ t ∧ ∃ i, (orthantFlow t x).val i < d) :
    ¬ Permanent realWitness intrinsic := by
  rintro ⟨δ,hδ,h⟩
  have h0 : ∀ i, 0 < globalOrbit x 0 i := by simpa [(globalOrbit_spec x).1] using hx
  have hd := h (globalOrbit x) h0 (by
    intro t ht i
    simpa only [perCapita_witness,field] using (globalOrbit_spec x).2 t ht i)
  have hall : ∀ᶠ t : ℝ in atTop, ∀ i, δ-(δ/2) ≤ globalOrbit x t i :=
    Filter.eventually_all.mpr fun i => (hd i (δ/2) (by positivity)).mono fun _ h' => h'.1
  obtain ⟨L,hL⟩ := eventually_atTop.mp hall
  obtain ⟨t,ht,i,hi⟩ := hdip (δ/2) (by positivity) (max L 0)
  rw [orthantFlow_coe ((le_max_right _ _).trans ht)] at hi
  linarith [hL t ((le_max_left _ _).trans ht) i]

theorem qualitative_failure_of_witness (h : ¬ Permanent realWitness intrinsic) :
    ¬ QualitativelyPermanent realWitness := by
  intro hq
  apply h
  exact hq realWitness (fun _ _ => ⟨Iff.rfl,Iff.rfl⟩) intrinsic
    ⟨interior,interior_pos,fun i => (perCapita_witness interior i).trans (interior_growth_zero i)⟩

def leastPopulation (z : Orthant) : ℝ := Finset.univ.inf' Finset.univ_nonempty z.val

theorem witness_on_boundary : ∀ z ∈ cycleSet witnessEdge, ∃ i, z.val i = 0 := by
  let F (i : Fin 6) : Set Orthant := {z | z.val i = 0}
  have hclosed : IsClosed (⋃ i, F i) := isClosed_iUnion_of_finite fun i =>
    isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const
  have hsub : cycleSet witnessEdge ⊆ ⋃ i, F i := by
    apply closure_minimal _ hclosed
    intro z hz
    obtain ⟨k,t,rfl⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr (witness_is_boundary_cycle.2.1 k t)
  intro z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hsub hz)
  exact ⟨i,hi⟩

/-- The least population tends to zero for every starting point in the open
basin; that same basin contains strictly positive states. -/
theorem basin_least_population_limit
    (hstable : AsymptoticallyStable (fun z t => orthantFlow t z) (cycleSet witnessEdge)) :
    ∃ W : Set Orthant, IsOpen W ∧ cycleSet witnessEdge ⊆ W ∧
      (∃ z ∈ W, ∀ i, 0 < z.val i) ∧ ∀ z ∈ W,
        Tendsto (fun t => leastPopulation (orthantFlow t z)) atTop (𝓝 0) := by
  obtain ⟨W,hW,hGW,hat⟩ := hstable.1
  have hne : (cycleSet witnessEdge).Nonempty :=
    ⟨witnessEdge 0 0, subset_closure (mem_iUnion.mpr ⟨0,0,rfl⟩)⟩
  obtain ⟨z,hz,hpos,_⟩ := positive_orbit_with_arbitrarily_small_densities
    (fun y t => orthantFlow t y) hne hGW hW witness_on_boundary hat
  refine ⟨W,hW,hGW,⟨z,hz,hpos⟩,?_⟩
  intro y hy
  rw [Metric.tendsto_nhds]
  intro ε hε
  let O := ⋃ i : Fin 6, {z : Orthant | z.val i < ε}
  have hO : IsOpen O := isOpen_iUnion fun i =>
    isOpen_lt ((continuous_apply i).comp continuous_subtype_val) continuous_const
  have hsub : cycleSet witnessEdge ⊆ O := by
    intro a ha
    obtain ⟨i,hi⟩ := witness_on_boundary a ha
    exact mem_iUnion.mpr ⟨i,by change a.val i < ε; rwa [hi]⟩
  filter_upwards [hat O hO hsub] with t ht
  obtain ⟨i,hi⟩ := mem_iUnion.mp (ht y hy)
  have hnn : 0 ≤ leastPopulation (orthantFlow t y) :=
    Finset.le_inf' _ _ fun j _ => (orthantFlow t y).property j
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hnn]
  exact (Finset.inf'_le _ (Finset.mem_univ i)).trans_lt hi

/-- Unconditional asymptotic stability of the four constructed connections for
the actual six-dimensional global flow, in the full nonnegative orthant. -/
theorem witness_cycle_attracts :
    AsymptoticallyStable (fun z t => orthantFlow t z) (cycleSet witnessEdge) :=
  (witness_attracts_of_boundary witnessEdge witness_is_boundary_cycle witness_boundary_attracts).1

theorem cycleNode_injective : Function.Injective cycleNode := by
  intro a b h
  have h1 := congrFun h 0
  have h4 := congrFun h 3
  fin_cases a <;> fin_cases b
  all_goals try rfl
  all_goals norm_num [cycleNode] at h1
  all_goals norm_num [cycleNode] at h4

theorem witness_cycle_invariant (t : ℝ) (ht : 0 ≤ t) :
    MapsTo (orthantFlow t) (cycleSet witnessEdge) (cycleSet witnessEdge) := by
  apply Set.MapsTo.closure _ (continuous_orthantFlow.comp (continuous_const.prodMk continuous_id))
  intro z hz
  obtain ⟨k,a,rfl⟩ := mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨k,t+a,(witnessEdge_translate k a t ht).symm⟩

theorem witness_cycle_image (t : ℝ) (ht : 0 ≤ t) :
    orthantFlow t '' cycleSet witnessEdge = cycleSet witnessEdge := by
  apply le_antisymm (witness_cycle_invariant t ht).image_subset
  have hc : Continuous (orthantFlow t) :=
    continuous_orthantFlow.comp (continuous_const.prodMk continuous_id)
  apply closure_minimal _ (witness_cycle_compact.image hc).isClosed
  intro z hz
  obtain ⟨k,a,rfl⟩ := mem_iUnion.mp hz
  exact ⟨witnessEdge k (a-t),subset_closure (mem_iUnion.mpr ⟨k,a-t,rfl⟩),
    by simpa using witnessEdge_translate k (a-t) t ht⟩

/-- The explicit integer matrix satisfies the two signed-cycle conditions,
avoids all four published motifs, has a positive equilibrium, and admits an
attracting heteroclinic cycle. The system and its sign pattern both fail
permanence. The theorem takes no inputs. -/
theorem six_species_counterexample :
    (∀ i, witnessA i i < 0) ∧
    (∀ s u tail, s ≠ u → freshVertices [u,s] tail →
      (witnessA u s :: returnEntries s u tail).prod ≤ 0 ∧
      ((witnessA u s :: returnEntries s u tail).prod < 0 →
        negativeFactors (witnessA u s :: returnEntries s u tail) = 1)) ∧
    (∀ m, ¬ Embeds m) ∧
    ((∀ i, 0 < interior i) ∧ field interior = 0) ∧
    Function.Injective cycleNode ∧ IsBoundaryCycle witnessEdge ∧
    IsCompact (cycleSet witnessEdge) ∧ (∀ t, 0 ≤ t →
      orthantFlow t '' cycleSet witnessEdge = cycleSet witnessEdge) ∧
    AsymptoticallyStable (fun z t => orthantFlow t z) (cycleSet witnessEdge) ∧
    ¬ Permanent realWitness intrinsic ∧ ¬ QualitativelyPermanent realWitness := by
  obtain ⟨hstable, x, hx, hdip⟩ :=
    witness_attracts_of_boundary witnessEdge witness_is_boundary_cycle witness_boundary_attracts
  have hfail := nonpermanence_of_orbit hx hdip
  exact ⟨negative_diagonal,cycle_product_and_count,avoids_motifs,⟨interior_pos,interior_equilibrium⟩,
    cycleNode_injective,witness_is_boundary_cycle,witness_cycle_compact,witness_cycle_image,
    hstable,hfail,qualitative_failure_of_witness hfail⟩

theorem open_basin_with_species_approaching_zero :
    ∃ W : Set Orthant, IsOpen W ∧ cycleSet witnessEdge ⊆ W ∧
      (∃ z ∈ W, ∀ i, 0 < z.val i) ∧ ∀ z ∈ W,
        Tendsto (fun t => leastPopulation (orthantFlow t z)) atTop (𝓝 0) :=
  basin_least_population_limit witness_cycle_attracts

end
end Maths.Counterexample
