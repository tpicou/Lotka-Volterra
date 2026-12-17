import Maths.SixSpeciesClassification.Hybrid.Joint60Cover

/-! A table of nonempty unions suffices if it contains every singleton
and is closed under compatible extension by one original record.
This covers arbitrary sublists without assuming maximality. -/
namespace Maths.SixSpeciesClassification.Hybrid.ExtraCB.Unions
open CondensedReturns
open ProfileAUVWMixtures (Mask)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def has (us : List Record) (d : Record) : Bool :=
  us.any fun e => decide (d.scope = e.scope ∧ d.high = e.high ∧ d.low = e.low)

def joined (d e : Record) : Record :=
  ⟨d.scope ||| e.scope,d.high ||| e.high,d.low ||| e.low⟩

def closed (rs us : List Record) : Bool :=
  rs.all fun d => has us d && us.all fun e =>
    decide (d.high &&& e.low = 0 → e.high &&& d.low = 0 → has us (joined d e) = true)

theorem has_mem {us : List Record} {d : Record} (ok : has us d = true) : d ∈ us := by
  unfold has at ok
  obtain ⟨e,he,same⟩ := List.any_eq_true.mp ok
  obtain ⟨a,b,c⟩ := of_decide_eq_true same
  have eq : d = e := by
    cases d
    cases e
    exact congr (congr (congrArg Record.mk a) b) c
  exact eq.symm ▸ he

theorem extend {rs us : List Record} {d e : Record}
    (ok : closed rs us = true) (hd : d ∈ rs) (he : e ∈ us)
    (pair : Compatible d e) : joined d e ∈ us := by
  unfold closed at ok
  have step := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok d hd)).2
  exact has_mem (of_decide_eq_true (List.all_eq_true.mp step e he) pair.1 pair.2)

/-- Every nonempty true selection is represented. The combined tail is
itself a record in the checked table, so the same word-conflict theorem
used on the input records applies to the inductive step. -/
theorem cover_of_closed {k : Nat × Nat} {rs us ds : List Record} {P : Mask → Fin 6 → Prop}
    (valid : (⟨k,rs ++ us⟩ : Entry).valid = true) (ok : closed rs us = true)
    (sub : ∀ d ∈ ds, d ∈ rs) (agree : (combine ds).agrees P) :
    combine ds = ⟨0,0,0⟩ ∨ combine ds ∈ us := by
  induction ds with
  | nil => exact .inl rfl
  | cons d ds ih =>
    have hd := sub d List.mem_cons_self
    have yes : d.agrees P := Joint60Cover.agrees_of_mem agree List.mem_cons_self
    have tail : (combine ds).agrees P :=
      combine_agrees ds P fun e h => Joint60Cover.agrees_of_mem agree (List.mem_cons_of_mem d h)
    right
    change joined d (combine ds) ∈ us
    rcases ih (fun e h => sub e (List.mem_cons_of_mem d h)) tail with empty | present
    · rw [empty]
      have one : joined d ⟨0,0,0⟩ = d := by
        cases d
        simp [joined]
      rw [one]
      unfold closed at ok
      exact has_mem (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok d hd)).1
    · exact extend ok hd present (compatible_of_agree valid
        (List.mem_append.mpr (.inl hd)) (List.mem_append.mpr (.inr present)) yes tail)

open Lean Elab Command in
run_cmd do
  for decl in #[``has_mem, ``extend, ``cover_of_closed] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.ExtraCB.Unions
