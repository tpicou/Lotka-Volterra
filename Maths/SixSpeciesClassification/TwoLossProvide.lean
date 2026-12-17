import Maths.SixSpeciesClassification.TwoLossPlacements
import Maths.SixSpeciesClassification.TwoLossComparison0
import Maths.SixSpeciesClassification.TwoLossComparison1
import Maths.SixSpeciesClassification.TwoLossComparison2
import Maths.SixSpeciesClassification.TwoLossComparison3
import Maths.SixSpeciesClassification.TwoLossComparison4
import Maths.SixSpeciesClassification.TwoLossComparison5
import Maths.SixSpeciesClassification.TwoLossMultipliers

/-! Transport the six comparisons to all 42 canonical placements. The
positive weights and dual multipliers are chosen once per realization. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.TwoLoss
open Maths.Counterexample CondensedFacetTransport

theorem all_valid : ∀ t ∈ templates, Valid t.1 t.2 := by
  unfold templates
  refine List.forall_mem_cons.mpr ⟨Comparison0.valid,?_⟩
  refine List.forall_mem_cons.mpr ⟨Comparison1.valid,?_⟩
  refine List.forall_mem_cons.mpr ⟨Comparison2.valid,?_⟩
  refine List.forall_mem_cons.mpr ⟨Comparison3.valid,?_⟩
  refine List.forall_mem_cons.mpr ⟨Comparison4.valid,?_⟩
  refine List.forall_mem_cons.mpr ⟨Comparison5.valid,?_⟩
  simp

theorem provide_for (d : Placement) (mem : d ∈ placements)
    (σ : Equiv.Perm (Fin 6)) (B : Interaction)
    (signs : Realizes d.key.1 d.key.2 (relabel σ B))
    (hp : PrincipalGrowth.PrincipalPositive 6 (Matrix.of (-B)))
    (row : Fin 4 → Fin 6)
    (hrow : ∀ i, Assignment.mapAt 6 d.code (row i) = Fin.ofNat 6 i.val) :
    ∃ p u, Multipliers row (fun i j => (Matrix.of (-B))⁻¹ (σ i) (σ j)) p u := by
  obtain ⟨member,π,code,hs,principal⟩ := realize_placement mem signs hp
  obtain ⟨p,u,hu⟩ := (all_valid _ member).multipliers _ hs principal
  have eq : π.symm ∘ up = row := by
    funext i
    apply π.injective
    rw [Function.comp_apply,Equiv.apply_symm_apply,code,hrow]
    fin_cases i <;> rfl
  have reindexed := hu.reindex π (fun i j => (Matrix.of (-B))⁻¹ (σ i) (σ j)) (by
    intro i j
    rw [mapped_inverse]
    rfl)
  rw [eq] at reindexed
  exact reindexed

open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  for decl in #[``strict, ``checked_placements, ``all_valid, ``realize_placement, ``provide_for] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.CondensedReturns.TwoLoss
