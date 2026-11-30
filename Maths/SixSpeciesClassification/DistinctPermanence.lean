import Maths.SixSpeciesClassification.DistinctPooledMeasure
import Maths.SixSpeciesClassification.Relabeling

namespace Maths.SixSpeciesClassification.DistinctPermanence
open Maths.Counterexample DistinctRealization DistinctCensus DistinctClauses
open Set MeasureTheory ProfileACompactFlow
noncomputable section

/-- Every invariant probability carried by a boundary chain has an invading species. -/
theorem boundary_growth {o : Fin 16} {B : Interaction} (hB : RealizesWith o B) (r q : State)
    (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0)
    (U : State) (hU : ∀ i, 0 < U i) (model : CompactBoxFlow.Model (vectorField B r) U)
    (K : TopologicalSpace.NonemptyCompacts (CompactBoxFlow.Box U))
    (chain : CompactChainLimits.InternallyChainTransitive (model.flow 1) (K : Set _))
    (step : model.flow 1 '' (K : Set _) = (K : Set _))
    (boundary : ∀ z ∈ (K : Set (CompactBoxFlow.Box U)), ∃ i, z.val i = 0)
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (inv : ∀ t ≥ 0, MeasurePreserving (model.flow t) μ μ)
    (carried : ∀ᵐ z ∂(μ : Measure _), z ∈ CompactFlowHull.hull model.flow 1 (K : Set _)) :
    ∃ i, 0 < ∫ z, perCapita B r z.val i ∂(μ : Measure (CompactBoxFlow.Box U)) := by
  by_contra! saturated
  obtain ⟨members,row,fit⟩ := DistinctReduction.residual_of_saturation hB r q hq heq
    U hU model K chain step boundary μ inv carried saturated
  obtain ⟨i,pos⟩ := DistinctPooledMeasure.residual_positive hB r q U hq heq model μ
    (fun t ht => inv t ht.1) members row fit
  exact (saturated i).not_gt pos

/-- Permanence for every combination of the four optional off-diagonal interactions. -/
theorem permanent {o : Fin 16} {B : Interaction} (hB : RealizesWith o B) (r q : State)
    (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0) : Permanent B r := by
  apply ProfileAChainCriterion.ranked_permanent_of_chain_conditions B r rank
    (positively_ranked hB) (diagonal_negative hB)
  intro U hU model K chain fixed boundary μ inv carried saturated
  obtain ⟨i,pos⟩ := boundary_growth hB r q hq heq U hU model K chain fixed
    (fun z hz => (ProfileAChainCriterion.value_eq_zero_iff U z).mp (boundary hz)) μ inv carried
  exact (saturated i).not_gt pos

/-- Permanence together with global existence, strict positivity and forward
uniqueness from each positive initial state. -/
theorem end_to_end {o : Fin 16} {B : Interaction} (hB : RealizesWith o B) (r q : State)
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

theorem qualitatively_permanent {o : Fin 16} {A : Interaction} (hA : RealizesWith o A) : QualitativelyPermanent A := by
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

/-- Direct parameter form. The four optional real coefficients are independently nonnegative. -/
theorem parameters_qualitatively_permanent (p : BulkDistinct.Parameters) (hp : BulkDistinct.Positives p) :
    QualitativelyPermanent (BulkDistinct.matrix p) := by
  have masks : ∀ a b c d : Bool, ∃ o : Fin 16, o.val.testBit 0 = a ∧
      o.val.testBit 1 = b ∧ o.val.testBit 2 = c ∧ o.val.testBit 3 = d := by decide
  obtain ⟨o,hm,hn,ht,hpbit⟩ := masks (decide (0 < p.m)) (decide (0 < p.n)) (decide (0 < p.t)) (decide (0 < p.p))
  apply qualitatively_permanent (o := o)
  intro i j
  have optional (x : ℝ) (hx : 0 ≤ x) :
      ProfileACanonical.RealizesSign (if 0 < x then 1 else 0) x := by
    by_cases h : 0 < x
    · simp [ProfileACanonical.RealizesSign,h]
    · simp [ProfileACanonical.RealizesSign,le_antisymm (le_of_not_gt h) hx]
  fin_cases i <;> fin_cases j <;>
    simp +decide [variant,pattern,hm,hn,ht,hpbit,BulkDistinct.matrix] <;>
    first | exact optional _ hp.m | exact optional _ hp.n | exact optional _ hp.t | exact optional _ hp.p
          | simp [ProfileACanonical.RealizesSign,hp.a,hp.b,hp.c,hp.d,hp.e,hp.f,hp.g,hp.h,hp.i,hp.j,hp.k,hp.l]

theorem canonical_qualitatively_permanent (o : Fin 16) (A : Interaction)
    (signs : ∀ i j, ProfileACanonical.RealizesSign (canonicalPattern o i j) (A i j)) :
    QualitativelyPermanent A := by
  apply (qualitative_relabel_iff (permutation o) A).mp
  apply qualitatively_permanent (o := o)
  intro i j
  rw [key_binding]
  exact signs _ _

/-- The census-labelled matrix has a unique positive global forward solution from every
positive initial state, and common permanence bounds for that realization. -/
theorem canonical_end_to_end (o : Fin 16) (B : Interaction)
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
end Maths.SixSpeciesClassification.DistinctPermanence
