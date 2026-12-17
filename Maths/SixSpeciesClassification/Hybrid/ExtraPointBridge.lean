import Maths.SixSpeciesClassification.Hybrid.CoveragePoints
import Maths.SixSpeciesClassification.Hybrid.WeakAssignments

/-! Convert a checked list of relabelings and a template refutation into
exact point obligations in the ordered support reduction. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Extra
open CondensedFacetTransport (signed)
open Points (Key PermanentKey)

def Resolves (xs : List Key) : Prop := ∀ k ∈ xs, PermanentKey k

theorem of_rows {rows : List OptionalPilot.Row} {A N : ℕ}
    (ok : rows.all (WeakInventory.checked A N) = true)
    (cycles : GraphDecision.cycleAccepts (signed A N) = true)
    (bad : Optional.Refuted A N) :
    Resolves (rows.map OptionalPilot.Row.key) := by
  intro k hk
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hk
  have align := List.all_eq_true.mp ok w hw
  unfold WeakInventory.checked at align
  exact Optional.permanent_of_assignment align cycles bad

theorem join {xs ys : List Key} (left : Resolves xs) (right : Resolves ys) :
    Resolves (xs ++ ys) := by
  intro k hk
  exact (List.mem_append.mp hk).elim (left k) (right k)

theorem remaining {xs : List Key} (proved : Resolves xs) (inScope : Key → Prop) :
    (∀ k, inScope k → PermanentKey k) ↔
      (∀ k, inScope k → k ∉ xs → PermanentKey k) := by
  constructor
  · exact fun h k hk _ => h k hk
  · intro h k hk
    by_cases found : k ∈ xs
    · exact proved k found
    · exact h k hk found

open Lean Elab Command in
run_cmd do
  for decl in #[``of_rows, ``join, ``remaining] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Extra
