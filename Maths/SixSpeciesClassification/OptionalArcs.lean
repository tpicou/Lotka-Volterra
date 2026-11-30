import Mathlib.Data.Fintype.Basic

/-! The cycle condition on a 27-member family of six-species sign patterns. -/
namespace Maths.SixSpeciesClassification.OptionalArcs

/-- Optional entries use 0 for absence, 1 for excitation and 2 for inhibition. -/
abbrev ArcSign := Fin 3

/-- The optional arcs in source-to-recipient order are 1→2, 2→6 and 1→5.
The hexadecimal masks encode the eleven prescribed off-diagonal arcs by source row. -/
def arrow (a b c : ArcSign) (src dst : Fin 6) : ArcSign :=
  if src = 0 ∧ dst = 1 then a
  else if src = 1 ∧ dst = 5 then b
  else if src = 0 ∧ dst = 4 then c
  else if (0x700100420 : Nat).testBit (6*src.val + dst.val) then 2
  else if (0x762908420 : Nat).testBit (6*src.val + dst.val) then 1 else 0

private abbrev inhibitors (e : ArcSign) : Nat := if e = 2 then 1 else 0

private abbrev closes (edge : Fin 6 → Fin 6 → ArcSign) (start current : Fin 6)
    (negatives : Nat) : Prop :=
  edge current start ≠ 0 → negatives + inhibitors (edge current start) = 1

/-- Every path continuation with fresh vertices and nonzero arrows closes
with exactly one inhibitory coefficient whenever a closing edge exists. -/
def pathCondition (edge : Fin 6 → Fin 6 → ArcSign) (start current : Fin 6)
    (used : List (Fin 6)) (negatives : Nat) : List (Fin 6) → Prop
  | [] => closes edge start current negatives
  | next :: tail => next ∉ used → edge current next ≠ 0 →
      pathCondition edge start next (next :: used) (negatives + inhibitors (edge current next)) tail

/-- With no fuel, verify explicitly that no fresh successor could occur. -/
def validPrefixes (edge : Fin 6 → Fin 6 → ArcSign) (start : Fin 6) :
    Nat → Fin 6 → List (Fin 6) → Nat → Bool
  | 0, current, used, negatives => decide (closes edge start current negatives) &&
      decide (∀ next : Fin 6, next ∉ used → edge current next ≠ 0 → False)
  | n+1, current, used, negatives => decide (closes edge start current negatives) &&
      decide (∀ next : Fin 6, next ∉ used → edge current next ≠ 0 →
        validPrefixes edge start n next (next :: used) (negatives + inhibitors (edge current next)) = true)

/-- The generic finite verifier covers paths of any length on which it succeeds. -/
theorem validPrefixes_sound (edge : Fin 6 → Fin 6 → ArcSign) (start : Fin 6) (fuel : Nat)
    (current : Fin 6) (used : List (Fin 6)) (negatives : Nat)
    (ok : validPrefixes edge start fuel current used negatives = true) (tail : List (Fin 6)) :
    pathCondition edge start current used negatives tail := by
  induction fuel generalizing current used negatives tail with
  | zero =>
    simp only [validPrefixes, Bool.and_eq_true, decide_eq_true_eq] at ok
    cases tail with
    | nil => exact ok.1
    | cons next tail => exact fun fresh edgeNonzero => (ok.2 next fresh edgeNonzero).elim
  | succ fuel ih =>
    simp only [validPrefixes, Bool.and_eq_true, decide_eq_true_eq] at ok
    cases tail with
    | nil => exact ok.1
    | cons next tail =>
      intro fresh edgeNonzero
      exact ih _ _ _ (ok.2 next fresh edgeNonzero) _

def satisfiesCycleCondition (a b c : ArcSign) : Bool :=
  decide (∀ start : Fin 6, validPrefixes (arrow a b c) start 5 start [start] 0 = true)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
/-- Exactly six of the 27 sign assignments satisfy the simple-cycle condition. -/
theorem optional_arc_cycle_rule : ∀ a b c : ArcSign,
    satisfiesCycleCondition a b c = decide (a ≠ 2 ∧ b ≠ 2 ∧ c ≠ 1 ∧ ¬ (a = 1 ∧ b = 1)) := by
  decide

/-- Pass the positive sign cases from the kernel calculation to arbitrary simple paths. -/
theorem every_simple_cycle_has_one_inhibitor (a b c : ArcSign)
    (h : a ≠ 2 ∧ b ≠ 2 ∧ c ≠ 1 ∧ ¬ (a = 1 ∧ b = 1))
    (start : Fin 6) (tail : List (Fin 6)) :
    pathCondition (arrow a b c) start start [start] 0 tail := by
  have ok : satisfiesCycleCondition a b c = true := by
    rw [optional_arc_cycle_rule]
    exact decide_eq_true h
  exact validPrefixes_sound _ start 5 _ _ _ ((of_decide_eq_true ok) start) tail

end Maths.SixSpeciesClassification.OptionalArcs
