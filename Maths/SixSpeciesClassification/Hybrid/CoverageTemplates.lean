import Maths.SixSpeciesClassification.Hybrid.CoveragePoints
import Maths.SixSpeciesClassification.Hybrid.TemplateBridge

/-! The ordered upper intervals use an explicit placement into one of the
551 optional templates. The input order is the census review priority order.
Every placement and both inverse identities are checked by places. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Templates
open CondensedFacetTransport (signed)
open All (rows)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def keys : Array Points.Key := orderedKeys%
  (include_str "../../../research/six-species-classification/ordered-coverage/coverage.templates")

def witnesses : Array ℕ := orderedPointCodes%
  (include_str "../../../research/six-species-classification/ordered-coverage/coverage.placements")

theorem key_count : keys.size = 551 := by decide +kernel

/-- Zero-based priority index, distinct from the original template ID. -/
def template (j : Fin 551) : Points.Key :=
  keys[j.val]'(by rw [key_count]; exact j.isLt)

def HasProof (k : Points.Key) : Prop :=
  GraphDecision.cycleAccepts (signed k.1 k.2) = true ∧ Optional.Refuted k.1 k.2

def Required : Prop := ∀ j : Fin 551, HasProof (template j)

def codeAt (u : ℕ) := witnesses[u]?.getD 0

def indexAt (u : ℕ) : Fin 551 := Fin.ofNat 551 (codeAt u % 1024)

def forwardAt (u : ℕ) (i : Vertex) : Vertex :=
  Fin.ofNat 6 (codeAt u / 1024 / 8^i.val % 8)

def inverseAt (u : ℕ) (i : Vertex) : Vertex :=
  Fin.ofNat 6 (codeAt u / 1024 / 8^(6+i.val) % 8)

def pass (u : ℕ) : Bool :=
  let k := template (indexAt u)
  places k.1 k.2 (row rows (u+946)).2 (forwardAt u) (inverseAt u)

theorem solved_at (u : ℕ) (ok : pass u = true)
    (good : HasProof (template (indexAt u))) : Solved (bits (row rows (u+946)).2) :=
  solved_of_template (p := forwardAt u) (q := inverseAt u) good.1 good.2 ok

theorem valid_at (u : ℕ) (ok : pass u = true)
    (good : HasProof (template (indexAt u))) : ValidRow (row rows (u+946)) :=
  valid_template (lo := (row rows (u+946)).1) (solved_at u ok good)

open Lean Elab Command in
run_cmd do
  for decl in #[``key_count,``solved_at,``valid_at] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Templates
