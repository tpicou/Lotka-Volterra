import Maths.SixSpeciesClassification.Hybrid.CoverageRefutation

/-! Ordered five-species supports use the first twenty slots. The last
ten bits are free in every interval. The solver sees just twenty variables. -/
namespace Maths.SixSpeciesClassification.Hybrid.Five
open Coverage

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Lean Elab Term in
elab "fiveRows% " file:term : term => do
  let .lit (.strVal raw) ← elabTerm file (some (mkConst ``String))
    | throwError "expected a text file of ordered five-species intervals"
  let lines := ((raw.replace "\r" "").trimAscii.toString.splitOn "\n")
  let rows ← lines.mapM fun line => do
    let [l,h] := line.splitOn " " | throwError "invalid interval {line}"
    let some lo := l.toNat? | throwError "invalid lower mask {l}"
    let some hi := h.toNat? | throwError "invalid upper mask {h}"
    unless decide (lo < 2^20) && decide (hi < 2^30) && (hi >>> 20) == 1023 &&
        (lo &&& hi) == lo do
      throwError "unusable interval {line}"
    return (lo,hi)
  return mkApp2 (mkConst ``Array.mk [.zero]) (mkConst ``Interval) (toExpr rows)

def rows : Rows := fiveRows%
  (include_str "../../../research/six-species-classification/five-coverage/five.rows")

theorem row_count : rows.size = 261 := by decide +kernel

coverage_refutation complete rows
  (include_str "../../../research/six-species-classification/five-coverage/five.cnf")
  (include_str "../../../research/six-species-classification/five-coverage/five.lrat")
  (include_str "../../../research/six-species-classification/five-coverage/five.rules")

theorem exhaustive : Exhaustive rows := complete

open Lean Elab Command in
run_cmd do
  for decl in #[``row_count,``exhaustive] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Five
