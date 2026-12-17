import Maths.SixSpeciesClassification.Hybrid.CoveragePoints

/-! Recover the original point checks from small batches of literal inputs.
Every redundant field is checked. No ordering or indexing fact is an axiom. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Points.Batch
open All (rows)

abbrev Entry := Interval × Key × ℕ

def index (e : Entry) : Fin 2230 := Fin.ofNat 2230 (e.2.2 % 4096)

def perm (e : Entry) (i : Vertex) : Vertex :=
  Fin.ofNat 6 (e.2.2 / 4096 / 8^i.val % 8)

def test (e : Entry) : Bool :=
  decide (representative (index e) = e.2.1) && matchesKey e.1 e.2.1 (perm e)

/-- Check the whole row and the full code, with the same default conventions
as the original arrays. In particular the order in both arrays is preserved. -/
theorem recover (xs : List Entry) (count : xs.length = 5716)
    (masks : xs.map Prod.fst = rows.toList.drop 2765)
    (codes : xs.map (fun e => e.2.2) = witnesses.toList)
    (checked : ∀ e ∈ xs, test e = true) (u : ℕ) (lt : u < 5716) :
    pass u = true := by
  have hu : u < xs.length := by rwa [count]
  let e := xs[u]
  have a := congrArg (fun l : List Interval => l[u]?) masks
  have b := congrArg (fun l : List ℕ => l[u]?) codes
  simp only [List.getElem?_map, List.getElem?_eq_getElem hu, Option.map_some,
    List.getElem?_drop, Array.getElem?_toList] at a b
  have ra : row rows (u+2765) = e.1 := by
    unfold row
    rw [Nat.add_comm u, ← a]
    rfl
  have rb : codeAt u = e.2.2 := by
    unfold codeAt
    rw [← b]
    rfl
  have ok := checked e (List.getElem_mem hu)
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  unfold pass
  rw [ra, show indexAt u = index e by simp only [indexAt,index,rb],
    show placementAt u = perm e by funext i; simp only [placementAt,perm,rb],ok.1]
  exact ok.2

open Lean Elab Term in
/-- The elaborator only prepares literal witnesses. The independent projection
equalities and the point predicates below verify its output. -/
elab "orderedPointBatches% " masks:term:max pairs:term:max codes:term:max chunk:num : term => do
  let read (file : Syntax) := do
    let .lit (.strVal raw) ← elabTerm file (some (mkConst ``String))
      | throwError "expected table text"
    return (raw.replace "\r" "").trimAscii.toString.splitOn "\n"
  let parse (s : String) := do
    let [a,b] := s.splitOn " " | throwError "invalid pair"
    let some i := a.toNat? | throwError "invalid support"
    let some j := b.toNat? | throwError "invalid sign"
    return (i,j)
  let rs ← ((← read masks).drop 2765).mapM parse
  let ks := (← (← read pairs).mapM parse).toArray
  let ws ← (← read codes).mapM fun s => do
    let some n := s.toNat? | throwError "invalid code"
    return n
  unless chunk.getNat > 0 && rs.length == 5716 && ks.size == 2230 && ws.length == rs.length do
    throwError "dimensions"
  let mut groups : Array (List Entry) := #[]
  let mut current : Array Entry := #[]
  for (r,w) in rs.zip ws do
    let some k := ks[w%4096]? | throwError "invalid index"
    current := current.push (r,k,w)
    if current.size == chunk.getNat then
      groups := groups.push current.toList
      current := #[]
  unless current.isEmpty do groups := groups.push current.toList
  return toExpr groups.toList

open Lean Elab Command in
run_cmd do
  let decl := ``recover
  let axioms ← Lean.collectAxioms decl
  for ax in axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
  logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Points.Batch
