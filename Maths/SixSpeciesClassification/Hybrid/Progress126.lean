import Maths.SixSpeciesClassification.Hybrid.Progress1435
import Maths.SixSpeciesClassification.Hybrid.Template126

/-! The next selected five-species host is also a broad six-species template. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Progress126
open Points (PermanentKey)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def fiveLeft := Progress552.fiveLeft.tail

theorem five_count : fiveLeft.length = 18 := by decide +kernel

theorem extend_five (checks : Assembly.Checked fiveLeft) :
    Assembly.Checked Progress552.fiveLeft :=
  Assembly.add (j := 207) Template126.cycles Template126.weak_refuted (by decide +kernel) checks

theorem criterion_of_pending
    (five : Assembly.Checked fiveLeft)
    (other : Assembly.Checked Assembly.otherIndices)
    (points : ∀ k ∈ Progress1435.pending, PermanentKey k) :
    CriterionSuffices :=
  Progress1435.criterion_of_pending (extend_five five) other points

theorem criterion_of_groups
    (five : Assembly.Checked fiveLeft)
    (other : Assembly.Checked Assembly.otherIndices)
    (additional : ∀ k ∈ Progress2028.extraLeft, PermanentKey k)
    (cohort : ∀ k ∈ Progress030.rest, PermanentKey k)
    (determinants : ∀ k ∈ ProgressTrio.panel, WallOptional.Excludes k)
    (outer : ∀ k ∈ Progress1435.outer, WallInput.Required k)
    (remaining : Extra.Resolves Outer66.remaining) :
    CriterionSuffices :=
  Progress1435.criterion_of_groups (extend_five five) other additional cohort determinants outer remaining

open Lean Elab Command in
run_cmd do
  for decl in #[``five_count,``extend_five,``criterion_of_pending,``criterion_of_groups] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Progress126
