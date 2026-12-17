import Maths.SixSpeciesClassification.CondensedFacetTransport

/-! Keys are the support and negative masks in the paper's table.
Bit 6*j+i represents an arrow j → i. The negative diagonal is implicit. -/
namespace Maths.SixSpeciesClassification.CondensedCatalogue

open Lean Elab Term in
elab "condensedRows% " file:term : term => do
  let .lit (.strVal raw) ← elabTerm file (some (mkConst ``String))
    | throwError "expected literal TSV"
  let lines := (raw.replace "\r" "").trimAscii.toString.splitOn "\n"
  unless lines.head? == some "support_hex\tnegative_hex" do
    throwError "unrecognized condensed-growth header"
  let parseHex (s : String) : TermElabM Nat := do
    unless s.length == 0 || s.length > 9 do
      return ← s.toList.foldlM (fun acc c => do
        if c.isDigit then return 16*acc + (c.toNat - '0'.toNat)
        if 'a' ≤ c && c ≤ 'f' then return 16*acc + 10 + (c.toNat - 'a'.toNat)
        throwError "unexpected hex digit in {s}") (0 : Nat)
    throwError "invalid mask length in {s}"
  let pairs ← lines.tail.mapM fun row => do
    let [a,b] := row.splitOn "\t" | throwError "invalid condensed-growth row {row}"
    return (← parseHex a, ← parseHex b)
  return toExpr pairs

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def keys : List (Nat × Nat) := condensedRows%
  (include_str "../../research/six-species-classification/condensed-growth.tsv")

/-- There are exactly 139 distinct pairs. The negative bits are supported,
and neither mask encodes self-interactions. -/
theorem table_checked :
    keys.length = 139 ∧ keys.Nodup ∧
      ∀ k ∈ keys, k.1 < 2^36 ∧ k.1 &&& k.2 = k.2 ∧ k.1 &&& 0x810204081 = 0 := by
  decide +kernel

inductive Verified : List (Nat × Nat) → Prop where
  | nil : Verified []
  | cons {a b : Nat} {xs : List (Nat × Nat)}
      (refutation : ∀ v, ¬ CondensedFacetRules.Valid a b v)
      (cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed a b) = true)
      (tail : Verified xs) : Verified ((a,b) :: xs)

theorem Verified.lookup {xs : List (Nat × Nat)} (ok : Verified xs) (k : Nat × Nat) (mem : k ∈ xs) :
    (∀ v, ¬ CondensedFacetRules.Valid k.1 k.2 v) ∧
      GraphDecision.cycleAccepts (CondensedFacetTransport.signed k.1 k.2) = true := by
  induction ok with
  | nil => simp at mem
  | cons refutation cycles tail ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨refutation,cycles⟩
    · exact ih later

end Maths.SixSpeciesClassification.CondensedCatalogue
