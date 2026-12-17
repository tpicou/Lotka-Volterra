import Maths.SixSpeciesClassification.Hybrid.FiveReduction
import Maths.SixSpeciesClassification.Hybrid.Template54

/-! Assemble the pilot, the 38 templates used by the reducible case and
the other 512 by their indices in the actual ordered table. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Assembly
open CondensedFacetTransport (signed)
open Templates (HasProof template)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def Checked (js : List (Fin 551)) : Prop := ∀ j ∈ js, HasProof (template j)

theorem empty : Checked [] := by
  intro j h
  cases h

theorem join {js ks : List (Fin 551)} (left : Checked js) (right : Checked ks) :
    Checked (js ++ ks) := by
  intro j h
  exact (List.mem_append.mp h).elim (left j) (right j)

theorem add {j : Fin 551} {a n : ℕ} {js : List (Fin 551)}
    (cycles : GraphDecision.cycleAccepts (signed a n) = true)
    (bad : Optional.Refuted a n)
    (same : template j = (a,n)) (rest : Checked js) : Checked (j :: js) := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl | tail
  · rw [same]
    exact ⟨cycles,bad⟩
  · exact rest i tail

theorem pilot : Checked [0] :=
  add (j := 0) Template54.cycles Template54.weak_refuted (by decide +kernel) empty

def otherIndices : List (Fin 551) :=
  (List.finRange 551).filter fun j => j != 0 && decide (j ∉ fiveIndices)

theorem other_count : otherIndices.length = 512 := by decide +kernel

theorem required (selected : Checked fiveIndices) (others : Checked otherIndices) :
    Templates.Required := by
  intro j
  by_cases zero : j = 0
  · subst j
    exact pilot 0 (by simp)
  by_cases small : j ∈ fiveIndices
  · exact selected j small
  · exact others j (List.mem_filter.mpr ⟨List.mem_finRange j, by simp [zero,small]⟩)

open Lean Elab Command in
run_cmd do
  for decl in #[``empty, ``join, ``add, ``pilot, ``other_count, ``required] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Assembly
