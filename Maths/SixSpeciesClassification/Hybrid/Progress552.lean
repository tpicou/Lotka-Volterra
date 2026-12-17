import Maths.SixSpeciesClassification.Hybrid.Progress2028
import Maths.SixSpeciesClassification.Hybrid.Template552

/-! The next selected five-species host is also a broad six-species template. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Progress552
open Points (PermanentKey)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def fiveLeft := Progress1347.fiveLeft.tail

theorem five_count : fiveLeft.length = 19 := by decide +kernel

theorem extend_five (checks : Assembly.Checked fiveLeft) :
    Assembly.Checked Progress1347.fiveLeft :=
  Assembly.add (j := 204) Template552.cycles Template552.weak_refuted (by decide +kernel) checks

theorem criterion_of_pending
    (five : Assembly.Checked fiveLeft)
    (other : Assembly.Checked Assembly.otherIndices)
    (points : ∀ k ∈ Progress2028.pending, PermanentKey k) :
    CriterionSuffices :=
  Progress2028.criterion_of_pending (extend_five five) other points

theorem criterion_of_groups
    (five : Assembly.Checked fiveLeft)
    (other : Assembly.Checked Assembly.otherIndices)
    (additional : ∀ k ∈ Progress2028.extraLeft, PermanentKey k)
    (cohort : ∀ k ∈ Progress030.rest, PermanentKey k)
    (determinants : ∀ k ∈ ProgressTrio.panel, WallOptional.Excludes k)
    (outer : Outer66.Required)
    (remaining : Extra.Resolves Outer66.remaining) :
    CriterionSuffices :=
  Progress2028.criterion_of_groups (extend_five five) other additional cohort determinants outer remaining

open Lean Elab Command in
run_cmd do
  for decl in #[``five_count,``extend_five,``criterion_of_pending,``criterion_of_groups] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Progress552
