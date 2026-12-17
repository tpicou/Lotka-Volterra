import Maths.SixSpeciesClassification.Hybrid.TemplateAssembly
import Maths.SixSpeciesClassification.Hybrid.CoverageTemplateRows
import Maths.SixSpeciesClassification.Hybrid.Template42
import Maths.SixSpeciesClassification.Hybrid.Template59
import Maths.SixSpeciesClassification.Hybrid.Template580
import Maths.SixSpeciesClassification.Hybrid.Template673
import Maths.SixSpeciesClassification.Hybrid.Template12
import Maths.SixSpeciesClassification.Hybrid.Template3
import Maths.SixSpeciesClassification.Hybrid.Template57
import Maths.SixSpeciesClassification.Hybrid.Template37

namespace Maths.SixSpeciesClassification.Hybrid.Coverage.StrongEightSection
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open All (rows)

/-- Indices in the ordered set of 551 templates, distinct from the source template IDs. -/
def leading : List (Fin 551) := [20, 21, 22, 23, 25, 26, 27, 29]
def keys : List Points.Key := leading.map Templates.template
def placements : List ℕ := [1, 6, 8, 19, 23, 24, 34, 40, 48, 60, 65, 74, 90, 105, 124, 128, 129, 136, 141, 169, 172, 207, 225, 245, 247, 253, 317, 387, 420, 444, 482, 768]

theorem checked : leading.length = 8 ∧ leading.Nodup ∧ keys.length = 8 ∧ keys.Nodup := by
  decide +kernel

theorem proved : Assembly.Checked leading :=
  Assembly.add (j := 20) Template42.cycles Template42.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 21) Template59.cycles Template59.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 22) Template580.cycles Template580.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 23) Template673.cycles Template673.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 25) Template12.cycles Template12.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 26) Template3.cycles Template3.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 27) Template57.cycles Template57.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 29) Template37.cycles Template37.weak_refuted (by decide +kernel) <|
  Assembly.empty

/-- Signed subpatterns of any of these eight templates under arbitrary relabeling. -/
theorem end_to_end (B : Interaction)
    (member : ∃ k ∈ keys, ∃ a n, Optional.Subpattern a n k.1 k.2 ∧
      ∃ σ, Realizes a n (relabel σ B)) :
    Maths.LotkaVolterra.QualitativelyPermanent B := by
  obtain ⟨k,hk,a,n,h,σ,signs⟩ := member
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
  exact Optional.permanent_of_relabel h (proved j hj).1 (proved j hj).2 B σ signs

theorem placement_check : placements.length = 32 ∧ placements.Nodup ∧
    ∀ u ∈ placements, u < 1819 ∧ Templates.indexAt u ∈ leading := by decide +kernel

theorem valid_at (u : ℕ) (hu : u < 1819) (mem : Templates.indexAt u ∈ leading) :
    ValidRow (row rows (u+946)) :=
  Templates.valid_at u (Templates.checked_all u hu) (proved _ mem)

theorem valid_rows : ∀ u ∈ placements, ValidRow (row rows (u+946)) := by
  intro u hu
  exact valid_at u (placement_check.2.2 u hu).1 (placement_check.2.2 u hu).2

open Lean Elab Command in
run_cmd do
  for decl in #[``checked, ``proved, ``end_to_end, ``placement_check, ``valid_at, ``valid_rows] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.StrongEightSection
