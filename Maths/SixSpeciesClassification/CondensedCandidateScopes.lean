import Maths.SixSpeciesClassification.CondensedReturnIndex

/-! Bind the input to the scanner transcript. The scanner and propagation
code help find the records. Neither is a premise in the return proof. -/
namespace Maths.SixSpeciesClassification.CondensedReturns

abbrev CandidateRow := (Nat × Nat) × List (Nat × Nat × Nat)

open Lean Elab Term in
elab "candidateRows% " file:term : term => do
  let .lit (.strVal raw) ← elabTerm file (some (mkConst ``String))
    | throwError "expected literal TSV"
  let lines := (raw.replace "\r" "").trimAscii.toString.splitOn "\n"
  unless lines.head? == some "support_hex\tnegative_hex\tcycle_support_masks" do
    throwError "unrecognized scope header"
  let hex (s : String) : TermElabM Nat := do
    if s.length == 0 || s.length > 16 then throwError "invalid word length"
    s.toList.foldlM (fun acc c => do
      if c.isDigit then return 16*acc + (c.toNat - '0'.toNat)
      if 'a' ≤ c && c ≤ 'f' then return 16*acc + 10 + (c.toNat - 'a'.toNat)
      throwError "unexpected hex digit in {s}") (0 : Nat)
  let pack (s : String) : TermElabM Nat := do
    let words ← (s.splitOn "+").mapM hex
    unless words.length == 6 do throwError "expected six species"
    return words.foldr (fun x acc => x + 2^64*acc) 0
  let data ← lines.tail.mapM fun row => do
    let [a,b,field] := row.splitOn "\t" | throwError "invalid scope row"
    let scopes ← (field.splitOn ",").mapM fun item => do
      let [s,h,l] := item.splitOn ":" | throwError "invalid scope record"
      return (← hex s, ← pack h, ← pack l)
    return ((← hex a, ← hex b), scopes)
  return toExpr data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def candidates : List CandidateRow := candidateRows%
  (include_str "../../research/six-species-classification/condensed-returns/scopes.tsv")

/-- Each of the two omitted scopes contains a support from which
no returning arrow can start, as proved in CondensedReturnPaths. -/
def omitted (k : Nat × Nat) (s : Nat) : Bool :=
  (k == (0x3a5992c24,0x810c00) && s == 0x21c000000000000) ||
  (k == (0x3a9530a28,0x430800) && s == 0x138000000000000)

theorem candidate_count :
    candidates.map Prod.fst = CondensedCatalogue.keys ∧
    (candidates.map (fun c => c.2.length)).sum = 602 ∧
    (candidates.flatMap (fun c =>
      (c.2.filter (fun d => omitted c.1 d.1)).map (fun d => (c.1,d.1)))) =
        [((0x3a5992c24,0x810c00),0x21c000000000000),
         ((0x3a9530a28,0x430800),0x138000000000000)] := by decide +kernel

/-- Match every retained scope in order and check the propagated signs
extend the raw signs from the scanner. -/
def matchesRow (e : Entry) (c : CandidateRow) : Bool :=
  let kept := c.2.filter (fun d => !omitted c.1 d.1)
  e.key == c.1 && e.records.length == kept.length &&
    (e.records.zip kept).all fun (r,d) =>
      r.scope == d.1 && (r.high &&& d.2.1) == d.2.1 && (r.low &&& d.2.2) == d.2.2

def matchesScanner (es : List Entry) : Bool :=
  es.length == candidates.length && (es.zip candidates).all (fun (e,c) => matchesRow e c)

end Maths.SixSpeciesClassification.CondensedReturns
