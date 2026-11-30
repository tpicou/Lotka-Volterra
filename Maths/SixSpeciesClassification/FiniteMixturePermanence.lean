import Maths.SixSpeciesClassification.Averaged4eMeasure
import Maths.SixSpeciesClassification.ResidentFacetInduction
import Maths.SixSpeciesClassification.ProfileAChainCriterion
import Maths.SixSpeciesClassification.ProfileAFlowExistence

/-! A finite weighted growth test for the original six-species equations.
The weights range over the occupied faces of a two-sided weak graph.
Zero-mass faces impose no population or growth sign conditions. -/
namespace Maths.SixSpeciesClassification.FiniteMixturePermanence
open Maths.Counterexample ProfileAFormalFaces ProfileACompactFlow
open FamilyFaceGeometry (cell)
open ProfileAUVWMixtures (Mask)
open Set MeasureTheory

/-- All positively weighted selections from the graph have an invading species. -/
def MixturesInvade (B : Interaction) (r : State) : Prop :=
  ∀ (active : Nat → Prop), ProfileAUVWCoverage.TwoSided B r active →
    ∀ (a : Finset Mask), (∀ s ∈ a, active s.val) →
    ∀ (w : a → ℝ), (∀ s, 0 < w s) → (∑ s, w s) = 1 →
    ∃ i, 0 < ∑ s, w s * formalRate B r (cell s.val) i

/-- Facet sinks and the finite mixture test suffice for permanence of the ODE. -/
theorem permanent {B : Interaction} (r q : State) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, perCapita B r q i = 0)
    (rank : Fin 6 → ℕ) (ranked : DissipativeBounds.PositiveRanked B rank)
    (diag : ∀ i, B i i < 0) (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (sinks : ProfileAProperGraphCommon.FacetSinks B r) (test : MixturesInvade B r) :
    Permanent B r := by
  classical
  apply ProfileAChainCriterion.ranked_permanent_of_chain_conditions B r rank ranked diag
  intro U hU model K chain fixed boundary μ inv carried sat
  have invI := fun t (ht : t ∈ Icc (0:ℝ) 1) => inv t ht.1
  let a := Averaged4eMeasure.occupied U μ
  let mass := InvariantPhysicalMeans.weight μ (populations U)
  have positive (s : Mask) : s ∈ a ↔ 0 < mass (cell s) :=
    Averaged4eMeasure.occupied_iff U μ s
  obtain ⟨nn,total,physical,decomp⟩ := invariant_physical_decomposition B r U model μ invI
  have sum_mass (f : Face → ℝ) :
      (∑ s : a, mass (cell s.val) * f (cell s.val)) = ∑ S, mass S * f S := by
    rw [Finset.sum_coe_sort a (fun s : Mask => mass (cell s) * f (cell s))]
    calc
      _ = ∑ s : Mask, mass (cell s) * f (cell s) := by
        apply Finset.sum_subset (Finset.subset_univ a)
        intro s _ outside
        rw [le_antisymm (le_of_not_gt (fun h => outside ((positive s).mpr h))) (nn _),zero_mul]
      _ = _ := Equiv.sum_comp cell (fun S => mass S * f S)
  have selection := Averaged4eMeasure.selection_data_of_principal principal r U model μ invI sat
  obtain ⟨active,graph,contains⟩ := Averaged4eMeasure.recurrent_graph_of_available principal
    r q U hq heq sinks hU model (ResidentFacetInduction.available_of_facet_sinks B r U
      principal sinks hU model) K chain fixed
    (fun z hz => (ProfileAChainCriterion.value_eq_zero_iff U z).mp (boundary hz))
    μ (inv 1 zero_le_one) carried selection
  obtain ⟨i,gain⟩ := test active graph a contains (fun s => mass (cell s.val))
    (fun s => (positive _).mp s.property) (by simpa using (sum_mass (fun _ => 1)).trans (by simpa using total))
  have identity (s : a) : InvariantPhysicalMeans.faceMean μ (populations U) (cell s.val) =
      formalFace B r (cell s.val) := by
    obtain ⟨res,abs⟩ := physical _ ((positive _).mp s.property)
    exact formalFace_unique_of_principal B r principal _ _ abs (fun j hj => (res j hj).2)
  have bound := sat i
  change (∫ z, perCapita B r z.val i ∂(μ : Measure (CompactBoxFlow.Box U))) ≤ 0 at bound
  rw [decomp, ← sum_mass] at bound
  simp_rw [identity] at bound
  exact (not_lt_of_ge bound) gain

theorem end_to_end {B : Interaction} (r q : State) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, perCapita B r q i = 0)
    (rank : Fin 6 → ℕ) (ranked : DissipativeBounds.PositiveRanked B rank)
    (diag : ∀ i, B i i < 0) (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (sinks : ProfileAProperGraphCommon.FacetSinks B r) (test : MixturesInvade B r) :
    Permanent B r ∧ ∀ z : State, (∀ i, 0 < z i) →
      ∃ x : ℝ → State, x 0 = z ∧ Solution B r x ∧ (∀ t ≥ 0, ∀ i, 0 < x t i) ∧
        ∀ y : ℝ → State, y 0 = z → Solution B r y → ∀ t ≥ 0, y t = x t := by
  refine ⟨permanent r q hq heq rank ranked diag principal sinks test, fun z hz => ?_⟩
  obtain ⟨x,hx0,hx,_⟩ := ProfileAFlowExistence.exists_ranked_solution B r z rank ranked diag
    (fun i => (hz i).le)
  exact ⟨x,hx0,hx,DissipativeBounds.solution_positive B r x hx (hx0 ▸ hz),
    fun y hy0 hy => ProfileAFlowExistence.solution_unique B r hy hx (hy0.trans hx0.symm)⟩

end Maths.SixSpeciesClassification.FiniteMixturePermanence
