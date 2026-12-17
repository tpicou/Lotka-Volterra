import Maths.SixSpeciesClassification.Hybrid.CoverageTemplates

/-! Check the upper masks against the specified signed templates. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Templates
open All (rows)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem checked_block (a : Fin 16) :
    ∀ b : Fin 114, a.val*114+b.val < 1819 → pass (a.val*114+b.val) = true := by
  fin_cases a <;> (as_aux_lemma => decide +kernel)

theorem checked_all (u : ℕ) (lt : u < 1819) : pass u = true := by
  have eq : u/114*114 + u%114 = u := by omega
  have h : pass (u/114*114 + u%114) = true :=
    checked_block ⟨u/114,by omega⟩ ⟨u%114,by omega⟩
      (show u/114*114 + u%114 < 1819 by omega)
  rwa [eq] at h

theorem template_rows (good : Required) (i : ℕ) (lo : 946 ≤ i) (hi : i < 2765) :
    ValidRow (row rows i) := by
  have h := valid_at (i-946) (checked_all _ (by omega)) (good _)
  rwa [Nat.sub_add_cancel lo] at h

open Lean Elab Command in
run_cmd do
  for decl in #[``checked_all,``template_rows] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Templates
