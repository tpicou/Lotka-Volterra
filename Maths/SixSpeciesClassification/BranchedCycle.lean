import Maths.SixSpeciesClassification.OptionalArcs

/-! Simple directed cycles of the four-cycle with an attached two-edge reciprocal path.
Bits 0 through 11 have the same source-to-recipient order as the supplementary verifier. -/
namespace Maths.SixSpeciesClassification.BranchedCycle

/-- Zero denotes a missing arrow in the unsigned graph. -/
def arrow (v w : Fin 6) : Nat :=
  match v.val, w.val with
  | 4, 0 => 1 | 2, 1 => 2 | 5, 1 => 4 | 3, 2 => 8 | 2, 3 => 16
  | 5, 3 => 32 | 0, 4 => 64 | 5, 4 => 128 | 1, 5 => 256
  | 3, 5 => 512 | 4, 5 => 1024 | 0, 5 => 2048 | _, _ => 0

/-- The five reciprocal cycles, the directed four-cycle, and the additional triangle. -/
def cycleMasks : List Nat := [65, 260, 24, 544, 1152, 298, 2177]

/-- The set of arrows used by a closed path with fresh intermediate vertices. -/
def traces (start current : Fin 6) (used : List (Fin 6)) (mask : Nat) :
    List (Fin 6) → Nat → Prop
  | [], result => arrow current start ≠ 0 ∧ result = mask ||| arrow current start
  | next :: rest, result => next ∉ used ∧ arrow current next ≠ 0 ∧
      traces start next (next :: used) (mask ||| arrow current next) rest result

private def closedOK (start current : Fin 6) (mask : Nat) : Prop :=
  arrow current start ≠ 0 → (mask ||| arrow current start) ∈ cycleMasks

private instance (start current : Fin 6) (mask : Nat) :
    Decidable (closedOK start current mask) := by unfold closedOK; infer_instance

private def covered (start : Fin 6) : Nat → Fin 6 → List (Fin 6) → Nat → Bool
  | 0, current, used, mask => decide (closedOK start current mask) &&
      decide (∀ next : Fin 6, next ∉ used → arrow current next ≠ 0 → False)
  | n+1, current, used, mask => decide (closedOK start current mask) &&
      decide (∀ next : Fin 6, next ∉ used → arrow current next ≠ 0 →
        covered start n next (next :: used) (mask ||| arrow current next) = true)

private theorem covered_sound (start : Fin 6) (fuel : Nat) (current : Fin 6)
    (used : List (Fin 6)) (mask : Nat) (ok : covered start fuel current used mask = true)
    (tail : List (Fin 6)) (result : Nat) (walk : traces start current used mask tail result) :
    result ∈ cycleMasks := by
  induction fuel generalizing current used mask tail with
  | zero =>
    simp only [covered, Bool.and_eq_true, decide_eq_true_eq] at ok
    cases tail with
    | nil => exact walk.2 ▸ ok.1 walk.1
    | cons next rest => exact (ok.2 next walk.1 walk.2.1).elim
  | succ n ih =>
    simp only [covered, Bool.and_eq_true, decide_eq_true_eq] at ok
    cases tail with
    | nil => exact walk.2 ▸ ok.1 walk.1
    | cons next rest =>
      exact ih _ _ _ (ok.2 next walk.1 walk.2.1) rest walk.2.2

set_option maxRecDepth 8000 in
private theorem complete : ∀ start : Fin 6, covered start 5 start [start] 0 = true := by decide

/-- A simple closed path of arbitrary stated length must traverse one of the seven masks. -/
theorem cycle_list_complete (start : Fin 6) (tail : List (Fin 6)) (result : Nat)
    (walk : traces start start [start] 0 tail result) : result ∈ cycleMasks :=
  covered_sound start 5 start [start] 0 (complete start) tail result walk

set_option maxRecDepth 8000 in
/-- Each listed mask is realized by the named species, in source-to-recipient order. -/
theorem cycle_list_realized : ∀ m ∈ cycleMasks,
    ∃ start tail, traces start start [start] 0 tail m := by
  intro m hm
  simp [cycleMasks] at hm
  rcases hm with h | h | h | h | h | h | h <;> subst m
  · exact ⟨0, [4], by simp only [traces]; decide⟩
  · exact ⟨1, [5], by simp only [traces]; decide⟩
  · exact ⟨2, [3], by simp only [traces]; decide⟩
  · exact ⟨3, [5], by simp only [traces]; decide⟩
  · exact ⟨4, [5], by simp only [traces]; decide⟩
  · exact ⟨1, [5, 3, 2], by simp only [traces]; decide⟩
  · exact ⟨0, [5, 4], by simp only [traces]; decide⟩

/-- This reduction applies to arbitrary arc deletions and arbitrary inhibitory signs.
The predicate on masks can for example count inhibitory arrows on each surviving cycle. -/
theorem test_all_signings (passes : Nat → Prop) :
    (∀ m ∈ cycleMasks, passes m) ↔
      ∀ start tail m, traces start start [start] 0 tail m → passes m := by
  constructor
  · intro h start tail m hm
    exact h m (cycle_list_complete start tail m hm)
  · intro h m hm
    obtain ⟨start, tail, ht⟩ := cycle_list_realized m hm
    exact h start tail m ht

open Maths.SixSpeciesClassification.OptionalArcs (ArcSign validPrefixes)

/-- On the fixed eleven strict signs, allow 4→5 and 1→6 to take arbitrary signs. -/
def twoExtra (a b : ArcSign) (src dst : Fin 6) : ArcSign :=
  if src = 3 ∧ dst = 4 then a
  else if src = 0 ∧ dst = 5 then b
  else if (0xa0900010 : Nat).testBit (6*src.val + dst.val) then 2
  else if (0x6a190a810 : Nat).testBit (6*src.val + dst.val) then 1 else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
/-- Four of the nine signed extensions pass the cycle condition. -/
theorem two_extra_cycle_gate : ∀ a b : ArcSign,
    decide (∀ start : Fin 6, validPrefixes (twoExtra a b) start 5 start [start] 0 = true) =
    decide (a ≠ 2 ∧ b ≠ 1) := by decide

end Maths.SixSpeciesClassification.BranchedCycle
