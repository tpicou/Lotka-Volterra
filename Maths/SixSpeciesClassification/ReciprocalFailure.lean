import Maths.SixSpeciesClassification.TwoSpeciesBlocks
import Maths.Counterexample.Permanence

namespace Maths.SixSpeciesClassification
open Finset Filter Topology Maths.Counterexample
noncomputable section

/-- A same-sign reciprocal pair gives a failing realization of the exact
six-species signs, including all other entries. The system has a strictly
positive equilibrium. No assumption on the other components is needed. -/
theorem reciprocal_failure_realization {A : Interaction} (hn : ∀ i, A i i < 0)
    {i j : Fin 6} (ne : i ≠ j) (product_pos : 0 < A i j * A j i) :
    ∃ B : Interaction, Maths.LotkaVolterra.SameSigns B A ∧ ∃ r : State,
      (∃ z : State, (∀ k, 0 < z k) ∧ ∀ k, perCapita B r z k = 0) ∧
      ¬ Maths.LotkaVolterra.Permanent B r := by
  classical
  by_contra absent
  have all_realizations : Maths.LotkaVolterra.QualitativelyPermanent A := by
    intro B signs r equilibrium
    by_contra fails
    exact absent ⟨B,signs,r,equilibrium,fails⟩
  let pair : Fin 2 ↪ Fin 6 := ⟨![i,j], by
    intro a b eq
    fin_cases a <;> fin_cases b <;> simp_all⟩
  have bad := cycle_product_nonpos_of_qualitative hn (qualitative_of_common all_realizations)
    (d := 1) pair (by intro a; apply pair.injective.ne; fin_cases a <;> decide)
  rw [Fin.prod_univ_two,show finRotate 2 0 = 1 by decide,show finRotate 2 1 = 0 by decide] at bad
  change A j i * A i j ≤ 0 at bad
  exact product_pos.not_ge (mul_comm (A j i) (A i j) ▸ bad)

end
end Maths.SixSpeciesClassification
