import Maths.SixSpeciesClassification.Hybrid.TemplateAssembly
import Maths.SixSpeciesClassification.Hybrid.CoverageTemplateRows
import Maths.SixSpeciesClassification.Hybrid.YieldFiveTemplates

namespace Maths.SixSpeciesClassification.Hybrid.Coverage.YieldFiveSection
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open All (rows)

/-- Indices in the ordered set of 551 templates, distinct from the source template IDs. -/
def selected : List (Fin 551) := [39, 55, 62, 65, 68]
def keys : List Points.Key := selected.map Templates.template
def placements : List ℕ := [54, 59, 78, 109, 134, 144, 180, 190, 193, 252, 333, 349, 384, 396, 502, 606, 681, 1045]

/-- The small-import proof uses exactly the same predicates as the assembly. -/
theorem same_predicates :
    OptionalLight.Subpattern = Optional.Subpattern ∧
    OptionalLight.checked = Optional.checked ∧
    OptionalLight.Valid = Optional.Valid ∧
    OptionalLight.Refuted = Optional.Refuted := ⟨rfl,rfl,rfl,rfl⟩

theorem checked : selected.length = 5 ∧ selected.Nodup ∧ keys.length = 5 ∧ keys.Nodup := by
  decide +kernel

theorem proved : Assembly.Checked selected :=
  Assembly.add (j := 39) Template682.cycles Template682.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 55) Template582.cycles Template582.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 62) Template654.cycles Template654.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 65) Template76.cycles Template76.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 68) Template23.cycles Template23.weak_refuted (by decide +kernel) <|
  Assembly.empty

/-- Signed subpatterns of any of these 5 templates under arbitrary relabeling. -/
theorem end_to_end (B : Interaction)
    (member : ∃ k ∈ keys, ∃ a n, Optional.Subpattern a n k.1 k.2 ∧
      ∃ σ, Realizes a n (relabel σ B)) :
    Maths.LotkaVolterra.QualitativelyPermanent B := by
  obtain ⟨k,hk,a,n,h,σ,signs⟩ := member
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
  exact Optional.permanent_of_relabel h (proved j hj).1 (proved j hj).2 B σ signs

theorem placement_check : placements.length = 18 ∧ placements.Nodup ∧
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
  have block0 : (List.range' 0 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [54, 59, 78, 109] := by
    as_aux_lemma => decide +kernel
  have block1 : (List.range' 114 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [134, 144, 180, 190, 193] := by
    as_aux_lemma => decide +kernel
  have block2 : (List.range' 228 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [252, 333] := by
    as_aux_lemma => decide +kernel
  have block3 : (List.range' 342 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [349, 384, 396] := by
    as_aux_lemma => decide +kernel
  have block4 : (List.range' 456 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [502] := by
    as_aux_lemma => decide +kernel
  have block5 : (List.range' 570 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [606, 681] := by
    as_aux_lemma => decide +kernel
  have block6 : (List.range' 684 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [] := by
    as_aux_lemma => decide +kernel
  have block7 : (List.range' 798 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [] := by
    as_aux_lemma => decide +kernel
  have block8 : (List.range' 912 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [] := by
    as_aux_lemma => decide +kernel
  have block9 : (List.range' 1026 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [1045] := by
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
  have ordered : ([54, 59, 78, 109] : List ℕ) ++
      ([134, 144, 180, 190, 193] : List ℕ) ++
      ([252, 333] : List ℕ) ++
      ([349, 384, 396] : List ℕ) ++
      ([502] : List ℕ) ++
      ([606, 681] : List ℕ) ++
      ([] : List ℕ) ++
      ([] : List ℕ) ++
      ([] : List ℕ) ++
      ([1045] : List ℕ) ++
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

end Maths.SixSpeciesClassification.Hybrid.Coverage.YieldFiveSection
