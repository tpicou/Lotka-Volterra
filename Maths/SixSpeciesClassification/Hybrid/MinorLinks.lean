import Maths.SixSpeciesClassification.Hybrid.MinorCheck

/-! Bind a signed determinant test to a DIMACS variable, a proved false
constant, or a proved true constant. Column permutations are checked
against a common dictionary. No total sign dichotomy is assumed. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorLinks
open Maths.Counterexample
open Coverage.Points (Key)
open MinorSigns (Columns value strict flip)
open MinorSigns.Choices
open MinorCheck (estimate estimate_holds)
noncomputable section

structure Meaning where
  columns : Columns
  negative : Bool

abbrev Dictionary := Nat → Option Meaning

def Binds (t : Dictionary) (v : Nat → Prop) (B : Interaction) (r : State) : Prop :=
  ∀ id d, t id = some d → (v id ↔ strict (value B r d.columns) d.negative)

/-- IDs outside the partial dictionary are supplied by another assignment. -/
def extend (t : Dictionary) (base : Nat → Prop) (B : Interaction) (r : State) (id : Nat) : Prop :=
  match t id with
  | some d => strict (value B r d.columns) d.negative
  | none => base id

theorem binds_extend (t : Dictionary) (base : Nat → Prop) (B : Interaction) (r : State) :
    Binds t (extend t base B r) B r := by
  intro id d hd
  simp [extend,hd]

/-- Codes 0 and 1 are internal sentinels. Only the remaining codes
can designate a variable in the external clause. -/
def test (v : Nat → Prop) (id : Nat) : Prop :=
  if id = 0 then False else if id = 1 then True else v id

structure Link where
  id : Nat
  positions : Species → Species

def fits (c : Columns) (negative : Bool) (p : Species → Species) (d : Meaning) : Bool :=
  decide (∀ i j, p i = p j → i = j) &&
  decide (∀ i, c i = d.columns (p i)) &&
  decide (∀ i j, i ≤ j → d.columns i ≤ d.columns j) &&
  decide (d.negative = if flip c then !negative else negative)

theorem fits_strict (B : Interaction) (r : State) (c : Columns) (negative : Bool)
    (p : Species → Species) (d : Meaning) (ok : fits c negative p d = true) :
    strict (value B r d.columns) d.negative ↔ strict (value B r c) negative := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨one,arranged⟩,order⟩,sign⟩ := ok
  rw [sign]
  exact (MinorSigns.sorted_strict B r c d.columns p
    (fun _ _ h => one _ _ h) arranged (fun _ _ h => order _ _ h) negative).symm

def check (key : Key) (t : Dictionary) (c : Columns) (negative : Bool) (a : Link) : Bool :=
  if a.id = 0 then
    let choices := estimate key 6 c
    !(if negative then choices.neg else choices.pos)
  else if a.id = 1 then
    decide (estimate key 6 c = if negative then onlyNeg else onlyPos)
  else
    match t a.id with
    | some d => fits c negative a.positions d
    | none => false

theorem check_sound {key : Key} {B : Interaction}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {t : Dictionary} {v : Nat → Prop} {r : State} (bound : Binds t v B r)
    (c : Columns) (negative : Bool) (a : Link) (ok : check key t c negative a = true) :
    test v a.id ↔ strict (value B r c) negative := by
  have real := estimate_holds diag fit r 6 c
  rw [check] at ok
  rw [test]
  by_cases zero : a.id = 0
  · rw [ite_eq_left zero] at ok ⊢
    refine iff_of_false id ?_
    intro sign
    cases negative with
    | false =>
      have yes := real.1 sign
      simp [yes] at ok
    | true =>
      have yes := real.2.1 sign
      simp [yes] at ok
  rw [ite_eq_right zero] at ok ⊢
  by_cases one : a.id = 1
  · rw [ite_eq_left one] at ok ⊢
    rw [of_decide_eq_true ok] at real
    apply iff_of_true trivial
    cases negative with
    | false => exact (pos_iff _).mp real
    | true => exact (neg_iff _).mp real
  rw [ite_eq_right one] at ok ⊢
  cases found : t a.id with
  | none => simp [found] at ok
  | some d =>
    rw [found] at ok
    exact (bound _ _ found).trans (fits_strict B r c negative a.positions d ok)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``binds_extend, ``fits_strict, ``check_sound] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.MinorLinks
