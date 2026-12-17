import Maths.SixSpeciesClassification.Hybrid.PlacementTable
import Maths.SixSpeciesClassification.Hybrid.TemplateAssembly
import Maths.SixSpeciesClassification.Hybrid.CoverageTemplateRows
import Maths.SixSpeciesClassification.Hybrid.YieldPlacesTemplates

namespace Maths.SixSpeciesClassification.Hybrid.Coverage.YieldPlacesSection
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open All (rows)

/-- Indices in the ordered set of 551 templates, distinct from the source template IDs. -/
def selected : List (Fin 551) := [108, 158, 159, 185, 237]
def keys : List Points.Key := selected.map Templates.template
def placements : List ℕ := [242, 243, 294, 373, 374, 375, 376, 382, 399, 400, 440, 447, 467, 494, 504, 551, 560, 561, 562, 565, 567, 571, 574, 576, 578, 586, 587, 645, 692, 698, 703, 745, 774, 835, 836, 837, 838, 848, 862, 864, 893, 922, 923, 959, 976, 1020, 1047, 1063, 1080, 1096, 1123, 1188, 1193, 1213, 1223, 1237, 1290, 1294, 1298, 1302, 1308, 1316, 1325, 1393, 1426, 1450, 1471, 1477, 1532, 1561, 1571, 1600, 1605, 1666, 1674, 1677, 1680, 1688, 1726, 1728, 1733, 1734, 1740, 1746, 1758, 1768, 1773, 1782, 1784]

/-- The small-import proof uses exactly the same predicates as the assembly. -/
theorem same_predicates :
    OptionalLight.Subpattern = Optional.Subpattern ∧
    OptionalLight.checked = Optional.checked ∧
    OptionalLight.Valid = Optional.Valid ∧
    OptionalLight.Refuted = Optional.Refuted := ⟨rfl,rfl,rfl,rfl⟩

theorem checked : selected.length = 5 ∧ selected.Nodup ∧ keys.length = 5 ∧ keys.Nodup := by
  decide +kernel

theorem proved : Assembly.Checked selected :=
  Assembly.add (j := 108) Template109.cycles Template109.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 158) Template111.cycles Template111.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 159) Template618.cycles Template618.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 185) Template139.cycles Template139.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 237) Template218.cycles Template218.weak_refuted (by decide +kernel) <|
  Assembly.empty

/-- Signed subpatterns of any of these 5 templates under arbitrary relabeling. -/
theorem end_to_end (B : Interaction)
    (member : ∃ k ∈ keys, ∃ a n, Optional.Subpattern a n k.1 k.2 ∧
      ∃ σ, Realizes a n (relabel σ B)) :
    Maths.LotkaVolterra.QualitativelyPermanent B := by
  obtain ⟨k,hk,a,n,h,σ,signs⟩ := member
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
  exact Optional.permanent_of_relabel h (proved j hj).1 (proved j hj).2 B σ signs

theorem placement_check : placements.length = 89 ∧ placements.Nodup ∧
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

end Maths.SixSpeciesClassification.Hybrid.Coverage.YieldPlacesSection
