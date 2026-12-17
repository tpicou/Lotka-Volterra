import Maths.SixSpeciesClassification.Hybrid.PointData

/-! Check all ordered copies of the exact residual keys. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Points
open All (rows)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def Through (n : ℕ) : Prop := ∀ i : ℕ, i < n → Batch.batchOk i = true

theorem through_zero : Through 0 := fun i h => (Nat.not_lt_zero i h).elim

theorem through_succ (n : ℕ) (prev : Through n) (ok : Batch.batchOk n = true) :
    Through (n+1) := by
  intro i hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | smaller
  · exact ok
  · exact prev i smaller

/- Each application of through_succ is its own checked declaration. The last
argument is reflexivity at true. The kernel therefore has to reduce the
actual test at this batch index to true, during elaboration and on replay.
Keeping the conversions separate bounds the working set of the checker. -/
open Lean Elab Command in
run_cmd do
  let base := (← getCurrNamespace) ++ `all_batches
  let yes := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  let mut prev := mkConst ``through_zero
  for i in [:179] do
    let name := if i+1 == 179 then base else base ++ Name.mkSimple s!"first_{i+1}"
    let value := mkApp3 (mkConst ``through_succ) (mkNatLit i) prev yes
    liftTermElabM <| addDecl <| Declaration.thmDecl {
      name, levelParams := [], type := mkApp (mkConst ``Through) (mkNatLit (i+1)), value }
    prev := mkConst name

theorem checked_all (u : ℕ) (lt : u < 5716) : pass u = true :=
  Batch.of_batches (fun i => all_batches i.val i.isLt) u lt

theorem point_rows (good : Required) (i : ℕ) (lo : 2765 ≤ i) (hi : i < 8481) :
    ValidRow (row rows i) := by
  have h := valid_at (i-2765) (checked_all _ (by omega)) (good _)
  rwa [Nat.sub_add_cancel lo] at h

open Lean Elab Command in
run_cmd do
  for decl in #[``all_batches,``checked_all,``point_rows] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Points
