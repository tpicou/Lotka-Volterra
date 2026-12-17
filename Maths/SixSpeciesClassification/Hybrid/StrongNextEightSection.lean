import Maths.SixSpeciesClassification.Hybrid.TemplateAssembly
import Maths.SixSpeciesClassification.Hybrid.CoverageTemplateRows
import Maths.SixSpeciesClassification.Hybrid.Template7
import Maths.SixSpeciesClassification.Hybrid.Template11
import Maths.SixSpeciesClassification.Hybrid.Template8
import Maths.SixSpeciesClassification.Hybrid.Template38
import Maths.SixSpeciesClassification.Hybrid.Template44
import Maths.SixSpeciesClassification.Hybrid.Template68
import Maths.SixSpeciesClassification.Hybrid.Template5
import Maths.SixSpeciesClassification.Hybrid.Template583

namespace Maths.SixSpeciesClassification.Hybrid.Coverage.StrongNextEightSection
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open All (rows)

/-- Indices in the ordered set of 551 templates, distinct from the source template IDs. -/
def leading : List (Fin 551) := [30, 31, 33, 34, 35, 36, 37, 38]
def keys : List Points.Key := leading.map Templates.template
def placements : List ℕ := [7, 22, 37, 39, 46, 53, 64, 66, 81, 93, 95, 97, 98, 108, 118, 123, 151, 157, 175, 177, 179, 181, 192, 209, 220, 264, 301, 320, 322, 326, 357, 370, 487, 617]

theorem checked : leading.length = 8 ∧ leading.Nodup ∧ keys.length = 8 ∧ keys.Nodup := by
  decide +kernel

theorem proved : Assembly.Checked leading :=
  Assembly.add (j := 30) Template7.cycles Template7.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 31) Template11.cycles Template11.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 33) Template8.cycles Template8.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 34) Template38.cycles Template38.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 35) Template44.cycles Template44.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 36) Template68.cycles Template68.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 37) Template5.cycles Template5.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 38) Template583.cycles Template583.weak_refuted (by decide +kernel) <|
  Assembly.empty

/-- Signed subpatterns of any of these eight templates under arbitrary relabeling. -/
theorem end_to_end (B : Interaction)
    (member : ∃ k ∈ keys, ∃ a n, Optional.Subpattern a n k.1 k.2 ∧
      ∃ σ, Realizes a n (relabel σ B)) :
    Maths.LotkaVolterra.QualitativelyPermanent B := by
  obtain ⟨k,hk,a,n,h,σ,signs⟩ := member
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
  exact Optional.permanent_of_relabel h (proved j hj).1 (proved j hj).2 B σ signs

theorem placement_check : placements.length = 34 ∧ placements.Nodup ∧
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

end Maths.SixSpeciesClassification.Hybrid.Coverage.StrongNextEightSection
