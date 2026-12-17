import Maths.SixSpeciesClassification.Hybrid.PlacementTable
import Maths.SixSpeciesClassification.Hybrid.TemplateAssembly
import Maths.SixSpeciesClassification.Hybrid.CoverageTemplateRows
import Maths.SixSpeciesClassification.Hybrid.YieldTwinLeft
import Maths.SixSpeciesClassification.Hybrid.YieldTwinRight

namespace Maths.SixSpeciesClassification.Hybrid.Coverage.YieldTwinSection
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open All (rows)

/-- Indices in the ordered set of 551 templates, distinct from the source template IDs. -/
def selected : List (Fin 551) := [45, 74, 142, 184, 227, 244]
def keys : List Points.Key := selected.map Templates.template
def placements : List ℕ := [70, 187, 329, 330, 377, 429, 559, 566, 568, 583, 588, 620, 675, 705, 738, 794, 834, 863, 865, 921, 926, 999, 1009, 1014, 1025, 1073, 1101, 1204, 1205, 1212, 1234, 1261, 1265, 1289, 1296, 1309, 1320, 1372, 1425, 1447, 1470, 1474, 1481, 1535, 1544, 1546, 1616, 1619, 1625, 1628, 1656, 1665, 1668, 1682, 1686, 1689, 1698, 1704, 1739, 1745, 1753, 1754, 1756, 1765, 1766, 1792, 1797]

/-- The small-import proof uses exactly the same predicates as the assembly. -/
theorem same_predicates :
    OptionalLight.Subpattern = Optional.Subpattern ∧
    OptionalLight.checked = Optional.checked ∧
    OptionalLight.Valid = Optional.Valid ∧
    OptionalLight.Refuted = Optional.Refuted := ⟨rfl,rfl,rfl,rfl⟩

theorem checked : selected.length = 6 ∧ selected.Nodup ∧ keys.length = 6 ∧ keys.Nodup := by
  decide +kernel

theorem proved : Assembly.Checked selected :=
  Assembly.add (j := 45) Template625.cycles Template625.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 74) Template586.cycles Template586.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 142) Template140.cycles Template140.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 184) Template129.cycles Template129.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 227) Template732.cycles Template732.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 244) Template683.cycles Template683.weak_refuted (by decide +kernel) <|
  Assembly.empty

/-- Signed subpatterns of any of these 6 templates under arbitrary relabeling. -/
theorem end_to_end (B : Interaction)
    (member : ∃ k ∈ keys, ∃ a n, Optional.Subpattern a n k.1 k.2 ∧
      ∃ σ, Realizes a n (relabel σ B)) :
    Maths.LotkaVolterra.QualitativelyPermanent B := by
  obtain ⟨k,hk,a,n,h,σ,signs⟩ := member
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
  exact Optional.permanent_of_relabel h (proved j hj).1 (proved j hj).2 B σ signs

theorem placement_check : placements.length = 67 ∧ placements.Nodup ∧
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

end Maths.SixSpeciesClassification.Hybrid.Coverage.YieldTwinSection
