import Maths.SixSpeciesClassification.TwoLossPlanData
import Maths.SixSpeciesClassification.TwoLossPlacements
import Maths.SixSpeciesClassification.FourGainCriterion

/-! Binding of the 206 partitions to the signed placements. The key
orders must agree and the four rows are checked individually against
the map from catalogue coordinates to template coordinates. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.TwoLoss
open Maths.Counterexample CondensedFacetTransport

def aligned (b : Batch) (d : Placement) : Bool :=
  b.key == d.key && (List.finRange 4).all fun i =>
    Assignment.mapAt 6 d.code (b.row i) == Fin.ofNat 6 i.val

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem plans_placed :
    batches.map Batch.key = placements.map Placement.key ∧
    batches.all (fun b => placements.any (aligned b)) = true := by
  decide +kernel

theorem placement_for {b : Batch} (hb : b ∈ batches) :
    ∃ d ∈ placements, b.key = d.key ∧
      ∀ i, Assignment.mapAt 6 d.code (b.row i) = Fin.ofNat 6 i.val := by
  have result : placements.any (aligned b) = true :=
    List.all_eq_true.mp plans_placed.2 b hb
  obtain ⟨d,hd,test⟩ := List.any_eq_true.mp result
  simp only [aligned,Bool.and_eq_true_iff,beq_iff_eq,List.all_eq_true,List.mem_finRange,
    true_implies] at test
  exact ⟨d,hd,test⟩

/-- A single choice of weights for a placement covers every type of
record for that signed key, including any unused groups. -/
theorem excludes_of_weights
    (weights : ∀ d ∈ placements, ∀ (σ : Equiv.Perm (Fin 6)) (B : Interaction),
      Realizes d.key.1 d.key.2 (relabel σ B) →
      PrincipalGrowth.PrincipalPositive 6 (Matrix.of (-B)) →
      ∀ row : Fin 4 → Fin 6, (∀ i, Assignment.mapAt 6 d.code (row i) = Fin.ofNat 6 i.val) →
        ∃ p u, Multipliers row (fun i j => (Matrix.of (-B))⁻¹ (σ i) (σ j)) p u) :
    ∀ e ∈ entries, ExcludesLocal e := by
  intro e he
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
  obtain ⟨d,hd,key,slots⟩ := placement_for hb
  intro σ B r q signs hq eq principal record mem agree v zero
  change Realizes b.key.1 b.key.2 (relabel σ B) at signs
  rw [key] at signs
  obtain ⟨p,hp⟩ := b.checked (List.all_eq_true.mp plans_valid b hb) mem
  exact p.excludes b.row record hp hq eq principal agree v zero
    (weights d hd σ B signs principal b.row slots)

end Maths.SixSpeciesClassification.CondensedReturns.TwoLoss
