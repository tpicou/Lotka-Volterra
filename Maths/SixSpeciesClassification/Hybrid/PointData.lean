import Maths.SixSpeciesClassification.Hybrid.PointBatch

/-! The two projections recover the actual tables. Every point will be
checked on a literal mask, a literal pair of signs and a literal code. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Points.Batch
open All (rows)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def batches : List (List Entry) := orderedPointBatches%
  (include_str "../../../research/six-species-classification/ordered-coverage/coverage.rows")
  (include_str "../../../research/six-species-classification/ordered-coverage/coverage.keys")
  (include_str "../../../research/six-species-classification/ordered-coverage/coverage.points")
  32

theorem sizes : batches.length = 179 ∧ batches.flatten.length = 5716 := by
  decide +kernel

theorem masks : batches.flatten.map Prod.fst = rows.toList.drop 2765 := by
  decide +kernel

theorem codes : batches.flatten.map (fun e => e.2.2) = witnesses.toList := by
  decide +kernel

def batchOk (i : ℕ) : Bool := (batches[i]?.getD []).all test

theorem of_batches (h : ∀ i : Fin 179, batchOk i.val = true)
    (u : ℕ) (lt : u < 5716) : pass u = true := by
  refine recover batches.flatten sizes.2 masks codes ?_ u lt
  intro e he
  obtain ⟨ys,hys,hy⟩ := List.mem_flatten.mp he
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hys
  have checked := h ⟨i,by rwa [← sizes.1]⟩
  change batchOk i = true at checked
  rw [batchOk,List.getElem?_eq_getElem hi] at checked
  change (batches[i]).all test = true at checked
  exact List.all_eq_true.mp checked e hy

open Lean Elab Command in
run_cmd do
  for decl in #[``sizes, ``masks, ``codes, ``of_batches] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Points.Batch
