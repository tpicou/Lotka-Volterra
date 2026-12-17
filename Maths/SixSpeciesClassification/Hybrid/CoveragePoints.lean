import Maths.SixSpeciesClassification.Hybrid.CoverageRows
import Maths.SixSpeciesClassification.CondensedFacetTransport

/-! Exact representatives for the residual point intervals. Each witness
checks the entire signed matrix, including every absent arc. No extra
interaction is allowed when transferring an exact permanence proof. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Points
open Maths.Counterexample
open CondensedFacetRules (pattern)
open CondensedFacetTransport (Realizes signed)
open All (rows)

abbrev Key := ℕ × ℕ

def PermanentKey (k : Key) : Prop :=
  ∀ B : Interaction, Realizes k.1 k.2 B → Maths.LotkaVolterra.QualitativelyPermanent B

/-- p maps the original signed key into the ordered coordinates. -/
def matchesKey (r : Interval) (k : Key) (p : Vertex → Vertex) : Bool :=
  decide (r.1 = r.2 ∧ Function.Injective p ∧
    ∀ i j, input (bits r.1) (p i) (p j) = signed k.1 k.2 i j)

theorem valid_of_match (r : Interval) (k : Key) (p : Vertex → Vertex)
    (checked : matchesKey r k p = true) (good : PermanentKey k) : ValidRow r := by
  unfold matchesKey at checked
  obtain ⟨eq,inj,matchAll⟩ := of_decide_eq_true checked
  let σ := Equiv.ofBijective p ⟨inj,Finite.surjective_of_injective inj⟩
  have signs : Realizes k.1 k.2 (relabel σ (matrix (bits r.1))) := by
    intro i j
    change ProfileACanonical.RealizesSign (pattern k.1 k.2 i j)
      (input (bits r.1) (p i) (p j) : ℝ)
    rw [matchAll i j]
    unfold signed
    generalize pattern k.1 k.2 i j = s
    fin_cases s <;> norm_num [ProfileACanonical.RealizesSign]
  have hp := (HKS.common_relabel_iff σ _).mp (good _ signs)
  intro b _ fit
  have hb : bits r.1 = b := below_antisymm fit.1 (by rw [eq]; exact fit.2)
  exact hb ▸ hp

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Lean Elab Term in
elab "orderedKeys% " file:term : term => do
  let .lit (.strVal raw) ← elabTerm file (some (mkConst ``String))
    | throwError "expected signed keys"
  let lines := ((raw.replace "\r" "").trimAscii.toString.splitOn "\n")
  let keys ← lines.mapM fun line => do
    let [a,n] := line.splitOn " " | throwError "invalid signed key {line}"
    let some arcs := a.toNat? | throwError "invalid support {a}"
    let some neg := n.toNat? | throwError "invalid sign mask {n}"
    unless decide (arcs < 2^36) && (neg &&& arcs) == neg do
      throwError "malformed key {line}"
    return (arcs,neg)
  return mkApp2 (mkConst ``Array.mk [.zero]) (mkConst ``Key) (toExpr keys)

open Lean Elab Term in
elab "orderedPointCodes% " file:term : term => do
  let .lit (.strVal raw) ← elabTerm file (some (mkConst ``String))
    | throwError "expected point witnesses"
  let lines := ((raw.replace "\r" "").trimAscii.toString.splitOn "\n")
  let codes ← lines.mapM fun line => do
    let some n := line.toNat? | throwError "invalid code {line}"
    return n
  return mkApp2 (mkConst ``Array.mk [.zero]) (mkConst ``Nat) (toExpr codes)

def keys : Array Key := orderedKeys%
  (include_str "../../../research/six-species-classification/ordered-coverage/coverage.keys")

def witnesses : Array ℕ := orderedPointCodes%
  (include_str "../../../research/six-species-classification/ordered-coverage/coverage.points")

theorem key_count : keys.size = 2230 := by decide +kernel

def representative (j : Fin 2230) : Key :=
  keys[j.val]'(by rw [key_count]; exact j.isLt)

def Required : Prop := ∀ j : Fin 2230, PermanentKey (representative j)

def codeAt (u : ℕ) := witnesses[u]?.getD 0

def indexAt (u : ℕ) : Fin 2230 := Fin.ofNat 2230 (codeAt u % 4096)

def placementAt (u : ℕ) (i : Vertex) : Vertex :=
  Fin.ofNat 6 (codeAt u / 4096 / 8^i.val % 8)

def pass (u : ℕ) : Bool :=
  matchesKey (row rows (u+2765)) (representative (indexAt u)) (placementAt u)

theorem valid_at (u : ℕ) (ok : pass u = true)
    (good : PermanentKey (representative (indexAt u))) : ValidRow (row rows (u+2765)) :=
  valid_of_match _ _ (placementAt u) ok good

open Lean Elab Command in
run_cmd do
  for decl in #[``valid_of_match,``key_count,``valid_at] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Points
