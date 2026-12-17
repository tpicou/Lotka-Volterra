import Maths.SixSpeciesClassification.CondensedFacetRules

/-! Certificate interface for the return-path query. The marked edge must
have both ends in some single scope whose entire list of sign tests holds.
Each record packs the six high and six low words with species zero first. -/
namespace Maths.SixSpeciesClassification.CondensedReturns
open ProfileAUVWMixtures ProfileAUVWClauses
open AveragedFamilyClauses (Check Literal holds code valuation satisfies_of_checked)

structure Record where
  scope : Nat
  high : Nat
  low : Nat
  deriving Inhabited

def Record.contains (r : Record) (s : Mask) : Prop := r.scope.testBit s.val = true

def Record.agrees (r : Record) (positive : Mask → Fin 6 → Prop) : Prop :=
  ∀ s i, resident s i = false →
    (r.high.testBit (64*i.val+s.val) = true → positive s i) ∧
    (r.low.testBit (64*i.val+s.val) = true → ¬ positive s i)

def Record.compatible (r t : Record) : Prop :=
  ∀ s i, resident s i = false →
    (r.high.testBit (64*i.val+s.val) = true → t.low.testBit (64*i.val+s.val) ≠ true) ∧
    (r.low.testBit (64*i.val+s.val) = true → t.high.testBit (64*i.val+s.val) ≠ true)

def Record.failures (r : Record) : List Literal :=
  (List.finRange 64).flatMap fun s => species.flatMap fun i =>
    if resident s i then [] else
      (if r.high.testBit (64*i.val+s.val) then [((flag s i true).code,false)] else []) ++
      (if r.low.testBit (64*i.val+s.val) then [((flag s i true).code,true)] else [])

def selector (side : Bool) (s : Mask) := (if side then 6101 else 6001) + s.val
def gate (k : Fin 128) (side : Bool) := 6201 + 2*k.val + (if side then 1 else 0)

inductive Rule where
  | base (r : Check)
  | choose (side : Bool)
  | pair (s t : Mask)
  | shared (s t : Mask)
  | gain (s t : Mask) (i : Fin 6)
  | mark (k : Fin 128) (s : Mask) (side : Bool)
  | miss (k : Fin 128)

def decodeRule (n : Nat) : Rule :=
  let arg (i : Nat) := Fin.ofNat 128 ((n/32) / 128^i)
  let s := Fin.ofNat 64 (arg 1).val
  let t := Fin.ofNat 64 (arg 2).val
  if n % 32 = 29 then
    match (arg 0).val with
    | 0 => .choose (decide (arg 1 ≠ 0))
    | 1 => .pair s t
    | 2 => .shared s t
    | 3 => .gain s t (Fin.ofNat 6 (arg 3).val)
    | 4 => .mark (arg 1) t (decide (arg 3 ≠ 0))
    | _ => .miss (arg 1)
  else .base (AveragedFamilyClauses.decodeCheck n)

def permitted : ProfileAUVWClauses.Rule → Bool
  | .sign .. | .physicalPos .. | .physicalIff .. | .full | .invader .. |
    .activeNonempty | .activePhysical .. | .next .. | .endpoint .. | .edgeSign .. => true
  | _ => false

def usable (rs : List Record) : Rule → Bool
  | .base (.common r) => permitted r
  | .shared s t => (s.val ||| t.val) == 63
  | .gain s t i => resident t i && !resident s i
  | .mark k s _ => (rs[k.val]?.getD default).scope.testBit s.val
  | .miss k => decide (k.val < rs.length)
  | _ => true

def literals (arcs neg : Nat) (rs : List Record) : Rule → List Literal
  | .base r => CondensedFacetRules.literals arcs neg r
  | .choose side => faces.map (fun s => (selector side s,true))
  | .pair s t => [(selector false s,false),(selector true t,false)] ++
      if s = t then [] else [((Atom.edge s t).code,true)]
  | .shared s t => [((Atom.edge s t).code,false)]
  | .gain s t i => [((Atom.edge s t).code,false),((flag s i true).code,true)]
  | .mark k s side => [(selector side s,false),(gate k side,true)]
  | .miss k => (gate k false,false) :: (gate k true,false) :: (rs[k.val]?.getD default).failures

def Valid (arcs neg : Nat) (rs : List Record) (v : Nat → Prop) : Prop :=
  ¬ v 8193 ∧ ∀ r, usable rs r = true → ∃ l ∈ literals arcs neg rs r, holds v l

def Refuted (arcs neg : Nat) (rs : List Record) : Prop := ∀ v, ¬ Valid arcs neg rs v

def checked (arcs neg : Nat) (rs : List Record) (r : Rule) (c : Sat.Clause) :=
  usable rs r && (literals arcs neg rs r).all
    (fun l => l == (8193,true) || c.any (fun n => dimacs n == code l))

def Sound (arcs neg : Nat) (rs : List Record) (f : Sat.Fmla) :=
  ∀ v, Valid arcs neg rs v → (valuation v).satisfies_fmla f

theorem leaf (arcs neg : Nat) (rs : List Record) (r : Rule) (c : Sat.Clause)
    (ok : checked arcs neg rs r c = true) : Sound arcs neg rs (Sat.Fmla.one c) := by
  intro v h
  obtain ⟨allowed,subset⟩ := Bool.and_eq_true_iff.mp ok
  exact satisfies_of_checked v h.1 _ c subset (h.2 r allowed)

theorem conjunction (arcs neg : Nat) (rs : List Record) (f g : Sat.Fmla)
    (a : Sound arcs neg rs f) (b : Sound arcs neg rs g) :
    Sound arcs neg rs (Sat.Fmla.and f g) :=
  fun v h => ProfileAProperGraphCommon.satisfy_and _ _ _ (a v h) (b v h)

theorem refute (arcs neg : Nat) (rs : List Record) (f : Sat.Fmla)
    (proof : f.proof Sat.Clause.nil) (bound : Sound arcs neg rs f) : Refuted arcs neg rs :=
  fun v h => proof _ (bound v h)

open Lean Elab Command Meta in
elab "condensed_return_refutation " n:ident arcs:num neg:num rs:term:max cnf:term:max trace:term:max
    origins:term:max : command => do
  let name := (← getCurrNamespace) ++ n.getId
  liftTermElabM do
    let records ← Term.elabTermEnsuringType rs (mkApp (mkConst ``List [.zero]) (mkConst ``Record))
    let records ← instantiateMVars records
    let specialize (c : Name) := mkApp3 (mkConst c) (mkNatLit arcs.getNat) (mkNatLit neg.getNat) records
    ProfileAUVWCheckedCNF.buildRefutation name cnf trace origins (specialize ``leaf)
      (specialize ``conjunction) (specialize ``Sound) (specialize ``refute) ``decodeRule

end Maths.SixSpeciesClassification.CondensedReturns
