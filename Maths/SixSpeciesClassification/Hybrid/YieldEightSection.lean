import Maths.SixSpeciesClassification.Hybrid.PlacementTable
import Maths.SixSpeciesClassification.Hybrid.TemplateAssembly
import Maths.SixSpeciesClassification.Hybrid.CoverageTemplateRows
import Maths.SixSpeciesClassification.Hybrid.YieldEightTemplates

namespace Maths.SixSpeciesClassification.Hybrid.Coverage.YieldEightSection
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open All (rows)

/-- Indices in the ordered set of 551 templates, distinct from the source template IDs. -/
def selected : List (Fin 551) := [80, 101, 105, 242, 449, 495, 524, 547]
def keys : List Points.Key := selected.map Templates.template
def placements : List ℕ := [257, 275, 323, 379, 386, 401, 404, 418, 484, 612, 634, 640, 652, 673, 687, 753, 818, 822, 840, 855, 924, 1026, 1050, 1054, 1293, 1364, 1367, 1696, 1803, 1806]

/-- The small-import proof uses exactly the same predicates as the assembly. -/
theorem same_predicates :
    OptionalLight.Subpattern = Optional.Subpattern ∧
    OptionalLight.checked = Optional.checked ∧
    OptionalLight.Valid = Optional.Valid ∧
    OptionalLight.Refuted = Optional.Refuted := ⟨rfl,rfl,rfl,rfl⟩

theorem checked : selected.length = 8 ∧ selected.Nodup ∧ keys.length = 8 ∧ keys.Nodup := by
  decide +kernel

theorem proved : Assembly.Checked selected :=
  Assembly.add (j := 80) Template485.cycles Template485.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 101) Template116.cycles Template116.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 105) Template32.cycles Template32.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 242) Template728.cycles Template728.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 449) Template453.cycles Template453.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 495) Template325.cycles Template325.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 524) Template296.cycles Template296.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 547) Template355.cycles Template355.weak_refuted (by decide +kernel) <|
  Assembly.empty

/-- Signed subpatterns of any of these 8 templates under arbitrary relabeling. -/
theorem end_to_end (B : Interaction)
    (member : ∃ k ∈ keys, ∃ a n, Optional.Subpattern a n k.1 k.2 ∧
      ∃ σ, Realizes a n (relabel σ B)) :
    Maths.LotkaVolterra.QualitativelyPermanent B := by
  obtain ⟨k,hk,a,n,h,σ,signs⟩ := member
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
  exact Optional.permanent_of_relabel h (proved j hj).1 (proved j hj).2 B σ signs

theorem placement_check : placements.length = 30 ∧ placements.Nodup ∧
    (List.range 1819).filter (fun u => decide (Templates.indexAt u ∈ selected)) = placements ∧
    ∀ u ∈ placements, u < 1819 ∧ Templates.indexAt u ∈ selected := by
  have filtered : (List.range 1819).filter (fun u => decide (Templates.indexAt u ∈ selected)) = placements := by
    have scan_ok : PlacementTable.scan selected PlacementTable.table = placements := by
      decide +kernel
    exact (PlacementTable.filter_eq selected).trans scan_ok
  refine ⟨by decide +kernel, by decide +kernel, filtered, ?_⟩
  intro u hu
  rw [← filtered] at hu
  obtain ⟨bound, member⟩ := List.mem_filter.mp hu
  exact ⟨List.mem_range.mp bound, of_decide_eq_true member⟩

theorem valid_at (u : ℕ) (hu : u < 1819) (mem : Templates.indexAt u ∈ selected) :
    ValidRow (row rows (u+946)) :=
  Templates.valid_at u (Templates.checked_all u hu) (proved _ mem)

theorem valid_rows : ∀ u ∈ placements, ValidRow (row rows (u+946)) := by
  intro u hu
  exact valid_at u (placement_check.2.2.2 u hu).1 (placement_check.2.2.2 u hu).2

open Lean Elab Command in
run_cmd do
  for decl in #[``same_predicates, ``checked, ``proved, ``end_to_end, ``placement_check, ``valid_at, ``valid_rows] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.YieldEightSection
