import Maths.SixSpeciesClassification.Hybrid.PlacementTable
import Maths.SixSpeciesClassification.Hybrid.TemplateAssembly
import Maths.SixSpeciesClassification.Hybrid.CoverageTemplateRows
import Maths.SixSpeciesClassification.Hybrid.YieldPairLeft
import Maths.SixSpeciesClassification.Hybrid.YieldPairRight

namespace Maths.SixSpeciesClassification.Hybrid.Coverage.YieldPairSection
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open All (rows)

/-- Indices in the ordered set of 551 templates, distinct from the source template IDs. -/
def selected : List (Fin 551) := [58, 60, 67, 79, 84, 93, 96, 100]
def keys : List Points.Key := selected.map Templates.template
def placements : List ℕ := [152, 163, 164, 171, 182, 258, 266, 273, 293, 307, 315, 316, 324, 430, 481, 485, 554, 665, 819, 823]

/-- The small-import proof uses exactly the same predicates as the assembly. -/
theorem same_predicates :
    OptionalLight.Subpattern = Optional.Subpattern ∧
    OptionalLight.checked = Optional.checked ∧
    OptionalLight.Valid = Optional.Valid ∧
    OptionalLight.Refuted = Optional.Refuted := ⟨rfl,rfl,rfl,rfl⟩

theorem checked : selected.length = 8 ∧ selected.Nodup ∧ keys.length = 8 ∧ keys.Nodup := by
  decide +kernel

theorem proved : Assembly.Checked selected :=
  Assembly.add (j := 58) Template71.cycles Template71.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 60) Template84.cycles Template84.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 67) Template80.cycles Template80.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 79) Template110.cycles Template110.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 84) Template114.cycles Template114.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 93) Template74.cycles Template74.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 96) Template98.cycles Template98.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 100) Template585.cycles Template585.weak_refuted (by decide +kernel) <|
  Assembly.empty

/-- Signed subpatterns of any of these 8 templates under arbitrary relabeling. -/
theorem end_to_end (B : Interaction)
    (member : ∃ k ∈ keys, ∃ a n, Optional.Subpattern a n k.1 k.2 ∧
      ∃ σ, Realizes a n (relabel σ B)) :
    Maths.LotkaVolterra.QualitativelyPermanent B := by
  obtain ⟨k,hk,a,n,h,σ,signs⟩ := member
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
  exact Optional.permanent_of_relabel h (proved j hj).1 (proved j hj).2 B σ signs

theorem placement_check : placements.length = 20 ∧ placements.Nodup ∧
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

end Maths.SixSpeciesClassification.Hybrid.Coverage.YieldPairSection
