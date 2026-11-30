import Maths.SixSpeciesClassification.AveragedFamilyFacetCertificate
import Maths.SixSpeciesClassification.AveragedFamilySubfacesCertificate
import Maths.SixSpeciesClassification.AveragedFamilyPlacementCertificate
import Maths.SixSpeciesClassification.Averaged4eRowExclusion
import Maths.SixSpeciesClassification.Relabeling

namespace Maths.SixSpeciesClassification.AveragedFamilyPermanence
open Maths.Counterexample ProfileACompactFlow Set MeasureTheory
open Averaged4eRealization Averaged4eMeasure Averaged4ePlacement
open AveragedFamilyClauses (cells)
noncomputable section

set_option maxRecDepth 10000 in
theorem ordinary_selections : cells.length = 77 ∧ cells.Nodup := by decide

theorem impossible {o : Fin 8} {B : Interaction} (hB : RealizesWith o B) (q : State)
    (hq : ∀ i, 0 < q i) (test : ProfileAUVWClauses.Query) : ImpossibleFor cells B q test := by
  intro w scenario
  obtain ⟨hp,rep⟩ := normalized_representation hB q hq
  have signs : AveragedFamilyOrders.Signed o (params B q) := by
    intro i j
    rw [rep]
    have same := PositiveEquilibriumNormalization.interaction_signs B q (diagonal_negative hB) hq i j
    exact ⟨fun e => same.2.2.mpr ((hB i j).1 e),fun e => same.2.1.mpr ((hB i j).2.1 e),
      fun e => same.1.mpr ((hB i j).2.2 e)⟩
  have valid := AveragedFamilyClauses.valid test o _ hp signs w scenario
  cases test with
  | facet => exact AveragedFamilyFinite.facet _ valid
  | subfaces => exact AveragedFamilyFinite.subfaces _ valid
  | root => exact AveragedFamilyFinite.root _ valid

/-- Every saturated boundary-chain probability must match one of the 77 ordinary rows. -/
theorem boundary_coverage {o : Fin 8} {B : Interaction} (hB : RealizesWith o B) (r q U : State)
    (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0)
    (hU : ∀ i, 0 < U i) (model : CompactBoxFlow.Model (vectorField B r) U)
    (K : TopologicalSpace.NonemptyCompacts (CompactBoxFlow.Box U))
    (chain : CompactChainLimits.InternallyChainTransitive (model.flow 1) (K : Set _))
    (step : model.flow 1 '' (K : Set _) = (K : Set _))
    (boundary : ∀ z ∈ (K : Set (CompactBoxFlow.Box U)), ∃ i, z.val i = 0)
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (inv : ∀ t ≥ 0, MeasurePreserving (model.flow t) μ μ)
    (carried : ∀ᵐ z ∂(μ : Measure _), z ∈ CompactFlowHull.hull model.flow 1 (K : Set _))
    (saturated : ∀ i, (∫ z, perCapita B r z.val i ∂(μ : Measure (CompactBoxFlow.Box U))) ≤ 0) :
    ∃ R ∈ cells, Matches B r (occupied U μ) R := by
  have checks := impossible hB q hq
  have conditions : ProfileAResidentPersistence.FaceConditions B r :=
    ⟨Averaged4ePrincipal.original_principal hB,escapes hB r q hq heq (checks .subfaces)⟩
  have d := selection_data hB r U model μ (fun t ht => inv t ht.1) saturated
  obtain ⟨active,graph,membership⟩ := recurrent_graph hB r q U hq heq conditions
    (sinks hB r q hq heq (checks .facet)) hU model K chain step boundary μ
    (inv 1 zero_le_one) carried d
  exact placement_for hB r q hq heq cells (fun _ h => (List.mem_filter.mp h).1)
    (checks .root) active graph _ d.nonempty membership d.compensate

theorem permanent {o : Fin 8} {B : Interaction} (hB : RealizesWith o B) (r q : State)
    (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0) : Permanent B r := by
  apply permanent_of_cell_coverage hB r q hq heq
  intro U hU model K chain step boundary μ inv carried saturated
  obtain ⟨R,member,fit⟩ := boundary_coverage hB r q U hq heq hU model K chain step boundary μ inv
    carried saturated
  obtain ⟨inAtlas,unguarded⟩ := List.mem_filter.mp member
  exact Averaged4eRowExclusion.selected_of_unguarded_row μ R inAtlas unguarded fit

/-- Permanence together with global existence, strict positivity and forward
uniqueness from each positive initial state. -/
theorem end_to_end {o : Fin 8} {B : Interaction} (hB : RealizesWith o B) (r q : State)
    (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0) :
    Permanent B r ∧ ∀ z : State, (∀ i, 0 < z i) →
      ∃ x : ℝ → State, x 0 = z ∧ Solution B r x ∧
        (∀ t ≥ 0, ∀ i, 0 < x t i) ∧
        ∀ y : ℝ → State, y 0 = z → Solution B r y → ∀ t ≥ 0, y t = x t := by
  refine ⟨permanent hB r q hq heq,fun z hz => ?_⟩
  obtain ⟨x,hx0,hx,_⟩ := ProfileAFlowExistence.exists_ranked_solution B r z rank
    (positively_ranked hB) (diagonal_negative hB) (fun i => (hz i).le)
  refine ⟨x,hx0,hx,DissipativeBounds.solution_positive B r x hx (hx0 ▸ hz),fun y hy0 hy => ?_⟩
  exact ProfileAFlowExistence.solution_unique B r hy hx (hy0.trans hx0.symm)

theorem qualitatively_permanent {o : Fin 8} {A : Interaction} (hA : RealizesWith o A) : QualitativelyPermanent A := by
  intro B signs r equilibrium
  obtain ⟨q,hq,heq⟩ := equilibrium
  apply permanent (o := o) (B := B) _ r q hq heq
  intro i j
  refine ⟨?_,fun h => (signs i j).2.mpr ((hA i j).2.1 h),
    fun h => (signs i j).1.mpr ((hA i j).2.2 h)⟩
  intro h
  have zero := (hA i j).1 h
  have transfer := signs i j
  rw [zero] at transfer
  exact le_antisymm (le_of_not_gt (fun hb => (lt_irrefl _) (transfer.2.mp hb)))
    (le_of_not_gt (fun hb => (lt_irrefl _) (transfer.1.mp hb)))

/-- Direct parameter form. The three optional real coefficients are independently nonnegative. -/
theorem parameters_qualitatively_permanent (p : BulkAveraged4e.Parameters) (hp : BulkAveraged4e.Positive p) :
    QualitativelyPermanent (BulkAveraged4e.matrix p) := by
  have masks : ∀ a b c : Bool, ∃ o : Fin 8, o.val.testBit 0 = a ∧
      o.val.testBit 1 = b ∧ o.val.testBit 2 = c := by decide
  obtain ⟨o,hu,hv,ht⟩ := masks (decide (0 < p.u)) (decide (0 < p.v)) (decide (0 < p.t))
  apply qualitatively_permanent (o := o)
  intro i j
  have optional (x : ℝ) (hx : 0 ≤ x) :
      ProfileACanonical.RealizesSign (if 0 < x then 1 else 0) x := by
    by_cases h : 0 < x
    · simp [ProfileACanonical.RealizesSign,h]
    · simp [ProfileACanonical.RealizesSign,le_antisymm (le_of_not_gt h) hx]
  fin_cases i <;> fin_cases j <;>
    simp +decide [variant,pattern,hu,hv,ht,BulkAveraged4e.matrix] <;>
    first | exact optional _ hp.u | exact optional _ hp.v | exact optional _ hp.t
          | simp [ProfileACanonical.RealizesSign,hp.a,hp.b,hp.c,hp.d,hp.e,hp.f,hp.g,hp.h,hp.i,hp.j,hp.k,hp.l]

/-- Canonical census keys in the bit order of `Averaged4eRealization.variant`. -/
def keys : Fin 8 → Nat × Nat :=
  ![(0x4e4509620, 0x440500400),
    (0x563909a10, 0x21900800),
    (0x2c7c18320, 0x240018200),
    (0x6631e8910, 0x21028800),
    (0x2e5c18320, 0x240018200),
    (0x4e9958520, 0x440018400),
    (0x5cbc28310, 0x9028200),
    (0x5cbc68310, 0x9028200)]

def permutation : Fin 8 → Equiv.Perm (Fin 6) :=
  ![⟨![0,1,2,3,4,5], ![0,1,2,3,4,5], by decide, by decide⟩,
    ⟨![0,1,2,3,5,4], ![0,1,2,3,5,4], by decide, by decide⟩,
    ⟨![0,1,4,2,3,5], ![0,1,3,4,2,5], by decide, by decide⟩,
    ⟨![0,1,3,2,5,4], ![0,1,3,2,5,4], by decide, by decide⟩,
    ⟨![0,1,4,2,3,5], ![0,1,3,4,2,5], by decide, by decide⟩,
    ⟨![0,1,3,2,4,5], ![0,1,3,2,4,5], by decide, by decide⟩,
    ⟨![0,1,5,2,3,4], ![0,1,3,4,5,2], by decide, by decide⟩,
    ⟨![0,1,5,2,3,4], ![0,1,3,4,5,2], by decide, by decide⟩]

def canonicalPattern (o : Fin 8) (i j : Fin 6) : ProfileACanonical.ArcSign :=
  if i = j ∨ (keys o).2.testBit (6*j.val+i.val) then 2
  else if (keys o).1.testBit (6*j.val+i.val) then 1 else 0

theorem distinct_keys : ∀ a b, keys a = keys b ↔ a = b := by decide

theorem key_binding : ∀ o i j, variant o i j =
    canonicalPattern o (permutation o i) (permutation o j) := by decide

theorem canonical_qualitatively_permanent (o : Fin 8) (A : Interaction)
    (signs : ∀ i j, ProfileACanonical.RealizesSign (canonicalPattern o i j) (A i j)) :
    QualitativelyPermanent A := by
  apply (qualitative_relabel_iff (permutation o) A).mp
  apply qualitatively_permanent (o := o)
  intro i j
  rw [key_binding]
  exact signs _ _

/-- The census-labelled matrix has a unique positive global forward solution from every
positive initial state, and common permanence bounds for that realization. -/
theorem canonical_end_to_end (o : Fin 8) (B : Interaction)
    (signs : ∀ i j, ProfileACanonical.RealizesSign (canonicalPattern o i j) (B i j))
    (r q : State) (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0) :
    Permanent B r ∧ ∀ z : State, (∀ i, 0 < z i) →
      ∃ x : ℝ → State, x 0 = z ∧ Solution B r x ∧ (∀ t ≥ 0, ∀ i, 0 < x t i) ∧
        ∀ y : ℝ → State, y 0 = z → Solution B r y → ∀ t ≥ 0, y t = x t := by
  refine ⟨canonical_qualitatively_permanent o B signs B (fun _ _ => ⟨Iff.rfl,Iff.rfl⟩) r
    ⟨q,hq,heq⟩,fun z hz => ?_⟩
  let σ := permutation o
  have disp : RealizesWith o (relabel σ B) := fun i j => key_binding o i j ▸ signs (σ i) (σ j)
  have hd (i : Fin 6) : B i i < 0 := (signs i i).2.2 (by simp [canonicalPattern])
  have ranked : DissipativeBounds.PositiveRanked B (rank ∘ σ.symm) := by
    intro i j neq gain
    have pos : 0 < relabel σ B (σ.symm i) (σ.symm j) := by simpa [relabel] using gain
    exact positively_ranked disp _ _ (fun e => neq (σ.symm.injective e)) pos
  obtain ⟨x,hx0,hx,_⟩ := ProfileAFlowExistence.exists_ranked_solution B r z _ ranked hd (fun i => (hz i).le)
  exact ⟨x,hx0,hx,DissipativeBounds.solution_positive B r x hx (hx0 ▸ hz),fun y hy0 hy =>
    ProfileAFlowExistence.solution_unique B r hy hx (hy0.trans hx0.symm)⟩

end
end Maths.SixSpeciesClassification.AveragedFamilyPermanence
