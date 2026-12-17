import Maths.SixSpeciesClassification.AveragedFamilyClauses

/-! Use one numbering convention throughout a raw SAT core. Mathlib
counts from zero, while the certificate and the sign rules count from one.
No Boolean variable is treated as a constant at this interface. -/
namespace Maths.SixSpeciesClassification.Hybrid.TraceBlocks
open AveragedFamilyClauses (Literal holds valuation)

abbrev Clauses := List (List Literal)

def All (v : Nat → Prop) (cs : Clauses) : Prop :=
  ∀ c ∈ cs, ∃ l ∈ c, holds v l

def literal : Sat.Literal → Literal
  | .pos i => (i+1,true)
  | .neg i => (i+1,false)

def decode (f : Sat.Fmla) : Clauses := f.map (fun c => List.map literal c)

theorem satisfy {f : Sat.Fmla} {v : Nat → Prop} (ok : All v (decode f)) :
    (valuation v).satisfies_fmla f := by
  constructor
  intro c hc
  obtain ⟨l,mem,hit⟩ := ok (List.map literal c) (List.mem_map.mpr ⟨c,hc,rfl⟩)
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
  apply Averaged4eClauses.sat_of_member _ _ a ha
  cases a with
  | pos i => exact not_not_intro hit
  | neg i => exact hit

theorem join {v : Nat → Prop} {cs : Clauses} (k : Nat)
    (first : All v (cs.take k)) (rest : All v (cs.drop k)) :
    All v cs := by
  intro c h
  rw [← List.take_append_drop k cs] at h
  exact (List.mem_append.mp h).elim (first c) (rest c)

theorem join3 {v : Nat → Prop} {cs : Clauses} (first second : Nat)
    (h₁ : All v (cs.take first))
    (h₂ : All v ((cs.drop first).take second))
    (h₃ : All v (cs.drop (first + second))) :
    All v cs := by
  exact join first h₁ (join second h₂ (by rw [List.drop_drop]; exact h₃))

open Lean Elab Command in
run_cmd do
  for decl in #[``satisfy,``join,``join3] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.TraceBlocks
