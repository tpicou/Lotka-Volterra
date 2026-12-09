import Maths.LotkaVolterraObstructions.Cycle
import Maths.LotkaVolterraObstructions.ProtectedRegion
import Maths.LotkaVolterraObstructions.BoundaryWindow
import Maths.LotkaVolterraObstructions.Trapping

/-! Arbitrarily long feedback loops defeat every uniform bound on signed
forbidden subgraphs for qualitative permanence. The actual realization has
integer coefficients and admits a positive equilibrium at every length. -/
namespace RelayChain
open Family Barriers Transverse Obstructions Set Filter Topology MeasureTheory

theorem contracting_cycle (m : ℕ) : ContractingCycle m :=
  contraction_of_connections (Cycle.connection m)

private theorem host_window (m : ℕ) :
    ∃ K : Set (Orthant m), IsCompact K ∧ Invariant K ∧ source m ∈ _root_.interior K ∧
      ∃ T > (0:ℝ), ∀ z ∈ K, transverseProduct z.val = 0 →
        (∫ t in (0:ℝ)..T, transverseRate (flow t z).val) < 0 := by
  obtain ⟨K,hK,inv,ha,region⟩ := protected_region m
  exact ⟨K,hK,inv,ha,BoundaryWindow.common_window K hK inv
    (fun z hz => (region z hz).1) (fun z hz => (region z hz).2.1)
    (fun z hz => (region z hz).2.2.1) (fun z hz => (region z hz).2.2.2) 0⟩

theorem small_population_orbit (m : ℕ) : SmallPopulationOrbit m := by
  obtain ⟨K,hK,inv,ha,T,hT,window⟩ := host_window m
  exact Trapping.small_population_of_window hK inv (positive_approach ha)
    (by norm_num [source,transverseProduct,node,lift,nodeCore]) hT window

/-- Every state in this open neighborhood approaches zero in its least
population at all sufficiently late real times. It contains positive states. -/
theorem open_basin (m : ℕ) :
    ∃ U : Set (Orthant m), IsOpen U ∧ source m ∈ U ∧
      (∃ z ∈ U, ∀ i, 0 < z.val i) ∧
      ∀ z ∈ U, Tendsto (fun t => Trapping.leastPopulation (flow t z).val) atTop (𝓝 0) := by
  obtain ⟨K,hK,inv,ha,T,hT,window⟩ := host_window m
  exact Trapping.open_basin_of_window hK inv ha
    (by norm_num [source,transverseProduct,node,lift,nodeCore]) hT window

theorem host_not_qualitatively_permanent (m : ℕ) : ¬ QualitativelyPermanent (host m) :=
  host_failure (small_population_orbit m)

theorem no_bounded_obstructions (k : ℕ) :
    ¬ ∃ forbidden : Set Pattern, (∀ P ∈ forbidden, Fintype.card P.V ≤ k) ∧
      ∀ H, Admissible H → (QualitativelyPermanent H ↔ ∀ P ∈ forbidden, ¬ Embeds P H) :=
  no_bounded_forbidden_family small_population_orbit k

theorem no_finite_obstructions :
    ¬ ∃ forbidden : Set Pattern, forbidden.Finite ∧
      ∀ H, Admissible H → (QualitativelyPermanent H ↔ ∀ P ∈ forbidden, ¬ Embeds P H) := by
  classical
  rintro ⟨F,finite,rule⟩
  let k := finite.toFinset.sup (fun P => Fintype.card P.V)
  exact no_bounded_obstructions k ⟨F,fun P hP =>
    Finset.le_sup (f := fun P => Fintype.card P.V) (finite.mem_toFinset.mpr hP),rule⟩

end RelayChain

#print axioms RelayChain.open_basin
#print axioms RelayChain.host_not_qualitatively_permanent
#print axioms RelayChain.no_bounded_obstructions
#print axioms RelayChain.no_finite_obstructions
