import Maths.SixSpeciesClassification.Hybrid.TemplateAssembly
import Maths.SixSpeciesClassification.Hybrid.CoverageTemplateRows
import Maths.SixSpeciesClassification.Hybrid.YieldSixTemplates

namespace Maths.SixSpeciesClassification.Hybrid.Coverage.YieldSixSection
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open All (rows)

/-- Indices in the ordered set of 551 templates, distinct from the source template IDs. -/
def selected : List (Fin 551) := [41, 44, 48, 49, 50, 59]
def keys : List Points.Key := selected.map Templates.template
def placements : List ℕ := [5, 33, 35, 42, 49, 52, 57, 89, 91, 100, 107, 111, 120, 126, 168, 170, 173, 185, 222, 228, 236, 239, 314, 318, 410, 483]

/-- The small-import proof uses exactly the same predicates as the assembly. -/
theorem same_predicates :
    OptionalLight.Subpattern = Optional.Subpattern ∧
    OptionalLight.checked = Optional.checked ∧
    OptionalLight.Valid = Optional.Valid ∧
    OptionalLight.Refuted = Optional.Refuted := ⟨rfl,rfl,rfl,rfl⟩

theorem checked : selected.length = 6 ∧ selected.Nodup ∧ keys.length = 6 ∧ keys.Nodup := by
  decide +kernel

theorem proved : Assembly.Checked selected :=
  Assembly.add (j := 41) Template50.cycles Template50.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 44) Template2.cycles Template2.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 48) Template70.cycles Template70.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 49) Template29.cycles Template29.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 50) Template4.cycles Template4.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 59) Template91.cycles Template91.weak_refuted (by decide +kernel) <|
  Assembly.empty

/-- Signed subpatterns of any of these 6 templates under arbitrary relabeling. -/
theorem end_to_end (B : Interaction)
    (member : ∃ k ∈ keys, ∃ a n, Optional.Subpattern a n k.1 k.2 ∧
      ∃ σ, Realizes a n (relabel σ B)) :
    Maths.LotkaVolterra.QualitativelyPermanent B := by
  obtain ⟨k,hk,a,n,h,σ,signs⟩ := member
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
  exact Optional.permanent_of_relabel h (proved j hj).1 (proved j hj).2 B σ signs

theorem placement_check : placements.length = 26 ∧ placements.Nodup ∧
    (List.range 1819).filter (fun u => decide (Templates.indexAt u ∈ selected)) = placements ∧
    ∀ u ∈ placements, u < 1819 ∧ Templates.indexAt u ∈ selected := by
  have partition : List.range 1819 =
      (List.range' 0 114) ++
      (List.range' 114 114) ++
      (List.range' 228 114) ++
      (List.range' 342 114) ++
      (List.range' 456 114) ++
      (List.range' 570 114) ++
      (List.range' 684 114) ++
      (List.range' 798 114) ++
      (List.range' 912 114) ++
      (List.range' 1026 114) ++
      (List.range' 1140 114) ++
      (List.range' 1254 114) ++
      (List.range' 1368 114) ++
      (List.range' 1482 114) ++
      (List.range' 1596 114) ++
      (List.range' 1710 109) := by
    as_aux_lemma => decide +kernel
  have block0 : (List.range' 0 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [5, 33, 35, 42, 49, 52, 57, 89, 91, 100, 107, 111] := by
    as_aux_lemma => decide +kernel
  have block1 : (List.range' 114 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [120, 126, 168, 170, 173, 185, 222] := by
    as_aux_lemma => decide +kernel
  have block2 : (List.range' 228 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [228, 236, 239, 314, 318] := by
    as_aux_lemma => decide +kernel
  have block3 : (List.range' 342 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [410] := by
    as_aux_lemma => decide +kernel
  have block4 : (List.range' 456 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [483] := by
    as_aux_lemma => decide +kernel
  have block5 : (List.range' 570 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [] := by
    as_aux_lemma => decide +kernel
  have block6 : (List.range' 684 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [] := by
    as_aux_lemma => decide +kernel
  have block7 : (List.range' 798 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [] := by
    as_aux_lemma => decide +kernel
  have block8 : (List.range' 912 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [] := by
    as_aux_lemma => decide +kernel
  have block9 : (List.range' 1026 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [] := by
    as_aux_lemma => decide +kernel
  have block10 : (List.range' 1140 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [] := by
    as_aux_lemma => decide +kernel
  have block11 : (List.range' 1254 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [] := by
    as_aux_lemma => decide +kernel
  have block12 : (List.range' 1368 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [] := by
    as_aux_lemma => decide +kernel
  have block13 : (List.range' 1482 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [] := by
    as_aux_lemma => decide +kernel
  have block14 : (List.range' 1596 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [] := by
    as_aux_lemma => decide +kernel
  have block15 : (List.range' 1710 109).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [] := by
    as_aux_lemma => decide +kernel
  have ordered : ([5, 33, 35, 42, 49, 52, 57, 89, 91, 100, 107, 111] : List ℕ) ++
      ([120, 126, 168, 170, 173, 185, 222] : List ℕ) ++
      ([228, 236, 239, 314, 318] : List ℕ) ++
      ([410] : List ℕ) ++
      ([483] : List ℕ) ++
      ([] : List ℕ) ++
      ([] : List ℕ) ++
      ([] : List ℕ) ++
      ([] : List ℕ) ++
      ([] : List ℕ) ++
      ([] : List ℕ) ++
      ([] : List ℕ) ++
      ([] : List ℕ) ++
      ([] : List ℕ) ++
      ([] : List ℕ) ++
      ([] : List ℕ) = placements := by
    as_aux_lemma => decide +kernel
  have filtered : (List.range 1819).filter (fun u => decide (Templates.indexAt u ∈ selected)) = placements := by
    simpa only [partition, List.filter_append, block0, block1, block2, block3, block4, block5, block6, block7, block8, block9, block10, block11, block12, block13, block14, block15] using ordered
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

end Maths.SixSpeciesClassification.Hybrid.Coverage.YieldSixSection
