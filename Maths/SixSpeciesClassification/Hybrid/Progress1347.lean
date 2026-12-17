import Maths.SixSpeciesClassification.Hybrid.Progress030
import Maths.SixSpeciesClassification.Hybrid.Wall1347Joint
import Maths.SixSpeciesClassification.Hybrid.Template135
import Maths.SixSpeciesClassification.Hybrid.Template695

/-! After the three joint-law cases and the second determinant template.
The reductions below still require the outstanding broad templates and point keys.
All counts refer to the exact masks in the ordered cover. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Progress1347
open Points (Key PermanentKey)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def added : Finset Key := Wall1347.keys.toFinset
def pending : Finset Key := Progress030.pending \ added

theorem added_count : added.card = 48 :=
  (List.toFinset_card_of_nodup Wall1347.checked.2).trans Wall1347.checked.1

theorem included : added ⊆ Extra.determinantRows.toFinset \ Progress414.added := by
  intro k hk
  refine Finset.mem_sdiff.mpr ⟨?_,Finset.disjoint_left.mp Wall1347.disjoint414 hk⟩
  apply List.mem_toFinset.mpr
  rw [← WallPanel.assigned_keys]
  exact Wall1347.member (List.mem_toFinset.mp hk)

theorem remaining_determinants :
    ((Extra.determinantRows.toFinset \ Progress414.added) \ added).card = 193 := by
  rw [Finset.card_sdiff_of_subset included,Progress414.remaining_determinants,added_count]

theorem added_subset : added ⊆ Progress030.pending :=
  included.trans Progress030.determinant_subset

theorem pending_count : pending.card = 1173 := by
  unfold pending
  rw [Finset.card_sdiff_of_subset added_subset,Progress030.pending_count,added_count]

theorem required_iff_pending :
    Points.Required ↔ ∀ k ∈ pending, PermanentKey k := by
  rw [Progress030.required_iff_pending]
  constructor
  · exact fun h k hk => h k (Finset.mem_sdiff.mp hk).1
  · intro h k hk
    by_cases present : k ∈ added
    · exact Wall1347.resolved k (List.mem_toFinset.mp present)
    · exact h k (Finset.mem_sdiff.mpr ⟨hk,present⟩)

def fiveLeft := Progress414.fiveLeft.tail.tail
theorem five_count : fiveLeft.length = 20 := by decide +kernel

theorem extend_five (checks : Assembly.Checked fiveLeft) :
    Assembly.Checked Progress414.fiveLeft :=
  Assembly.add (j := 131) Template135.cycles Template135.weak_refuted (by decide +kernel)
    (Assembly.add (j := 198) Template695.cycles Template695.weak_refuted (by decide +kernel) checks)

theorem criterion_of_pending
    (five : Assembly.Checked fiveLeft)
    (other : Assembly.Checked Assembly.otherIndices)
    (points : ∀ k ∈ pending, PermanentKey k) :
    CriterionSuffices :=
  Progress030.criterion_of_pending (extend_five five) other
    (Progress030.required_iff_pending.mp (required_iff_pending.mpr points))

theorem criterion_of_groups
    (five : Assembly.Checked fiveLeft)
    (other : Assembly.Checked Assembly.otherIndices)
    (additional : ∀ k ∈ Extra.extraLeft, PermanentKey k)
    (cohort : ∀ k ∈ Progress030.rest, PermanentKey k)
    (panel : ∀ k ∈ WallPanel.panel.tail.tail, WallOptional.Excludes k)
    (portfolio : WallInput.Required (Portfolio2028.arcs,Portfolio2028.negatives))
    (outer : Outer66.Required)
    (remaining : Extra.Resolves Outer66.remaining) :
    CriterionSuffices :=
  Progress030.criterion_of_groups (extend_five five) other additional cohort
    (Wall1347.panel_tail Trace1347.excludes panel) portfolio outer remaining

open Lean Elab Command in
run_cmd do
  for decl in #[``added_count,``included,``remaining_determinants,``added_subset,``pending_count,
      ``required_iff_pending,``five_count,``extend_five,``criterion_of_pending,``criterion_of_groups] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Progress1347
