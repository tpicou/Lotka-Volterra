import Maths.SixSpeciesClassification.Hybrid.CoverageClauses

/-! Concrete lower and upper support masks for the exhaustion argument. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.All

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Lean Elab Term in
elab "orderedRows% " file:term : term => do
  let .lit (.strVal raw) ← elabTerm file (some (mkConst ``String))
    | throwError "expected a text file of ordered support intervals"
  let lines := ((raw.replace "\r" "").trimAscii.toString.splitOn "\n")
  let rows ← lines.mapM fun line => do
    let [l,h] := line.splitOn " " | throwError "invalid interval {line}"
    let some lo := l.toNat? | throwError "invalid lower mask {l}"
    let some hi := h.toNat? | throwError "invalid upper mask {h}"
    unless decide (hi < 2^30) && (lo &&& hi) == lo do
      throwError "unusable interval {line}"
    return (lo,hi)
  return mkApp2 (mkConst ``Array.mk [.zero]) (mkConst ``Interval) (toExpr rows)

def rows : Rows := orderedRows%
  (include_str "../../../research/six-species-classification/ordered-coverage/coverage.rows")

theorem row_count : rows.size = 8481 := by decide +kernel

end Maths.SixSpeciesClassification.Hybrid.Coverage.All
