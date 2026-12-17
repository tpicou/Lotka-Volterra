import Maths.SixSpeciesClassification.Hybrid.TemplateAssembly
import Maths.SixSpeciesClassification.Hybrid.CoverageTemplateRows
import Maths.SixSpeciesClassification.Hybrid.SmallElevenTemplates

namespace Maths.SixSpeciesClassification.Hybrid.Coverage.SmallElevenSection
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open All (rows)

/-- Indices in the ordered set of 551 templates, distinct from the source template IDs. -/
def selected : List (Fin 551) := [40, 46, 47, 51, 52, 61, 69, 71, 82, 97, 107]
def keys : List Points.Key := selected.map Templates.template
def placements : List ℕ := [20, 25, 26, 28, 30, 62, 75, 76, 80, 83, 84, 86, 104, 114, 121, 137, 138, 140, 143, 145, 150, 154, 155, 159, 161, 189, 195, 211, 213, 233, 241, 248, 250, 260, 262, 265, 271, 283, 286, 290, 291, 295, 297, 334, 344, 361, 371, 388, 394, 406, 414, 423, 425, 427, 436, 442, 448, 453, 456, 457, 468, 522, 572, 577, 615, 638, 646, 669, 683, 693, 704, 709, 715, 716, 718, 750, 775, 782, 910, 991, 1021, 1098, 1124, 1142, 1146, 1228, 1238, 1417, 1440, 1478, 1562, 1572, 1759, 1769, 1774]

/-- The small-import proof uses exactly the same predicates as the assembly. -/
theorem same_predicates :
    OptionalLight.Subpattern = Optional.Subpattern ∧
    OptionalLight.checked = Optional.checked ∧
    OptionalLight.Valid = Optional.Valid ∧
    OptionalLight.Refuted = Optional.Refuted := ⟨rfl,rfl,rfl,rfl⟩

theorem checked : selected.length = 11 ∧ selected.Nodup ∧ keys.length = 11 ∧ keys.Nodup := by
  decide +kernel

theorem proved : Assembly.Checked selected :=
  Assembly.add (j := 40) Template24.cycles Template24.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 46) Template45.cycles Template45.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 47) Template41.cycles Template41.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 51) Template13.cycles Template13.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 52) Template43.cycles Template43.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 61) Template703.cycles Template703.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 69) Template66.cycles Template66.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 71) Template34.cycles Template34.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 82) Template87.cycles Template87.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 97) Template85.cycles Template85.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 107) Template97.cycles Template97.weak_refuted (by decide +kernel) <|
  Assembly.empty

/-- Signed subpatterns of any of these 11 templates under arbitrary relabeling. -/
theorem end_to_end (B : Interaction)
    (member : ∃ k ∈ keys, ∃ a n, Optional.Subpattern a n k.1 k.2 ∧
      ∃ σ, Realizes a n (relabel σ B)) :
    Maths.LotkaVolterra.QualitativelyPermanent B := by
  obtain ⟨k,hk,a,n,h,σ,signs⟩ := member
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
  exact Optional.permanent_of_relabel h (proved j hj).1 (proved j hj).2 B σ signs

theorem placement_check : placements.length = 95 ∧ placements.Nodup ∧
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
  have block0 : (List.range' 0 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [20, 25, 26, 28, 30, 62, 75, 76, 80, 83, 84, 86, 104] := by
    as_aux_lemma => decide +kernel
  have block1 : (List.range' 114 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [114, 121, 137, 138, 140, 143, 145, 150, 154, 155, 159, 161, 189, 195, 211, 213] := by
    as_aux_lemma => decide +kernel
  have block2 : (List.range' 228 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [233, 241, 248, 250, 260, 262, 265, 271, 283, 286, 290, 291, 295, 297, 334] := by
    as_aux_lemma => decide +kernel
  have block3 : (List.range' 342 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [344, 361, 371, 388, 394, 406, 414, 423, 425, 427, 436, 442, 448, 453] := by
    as_aux_lemma => decide +kernel
  have block4 : (List.range' 456 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [456, 457, 468, 522] := by
    as_aux_lemma => decide +kernel
  have block5 : (List.range' 570 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [572, 577, 615, 638, 646, 669, 683] := by
    as_aux_lemma => decide +kernel
  have block6 : (List.range' 684 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [693, 704, 709, 715, 716, 718, 750, 775, 782] := by
    as_aux_lemma => decide +kernel
  have block7 : (List.range' 798 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [910] := by
    as_aux_lemma => decide +kernel
  have block8 : (List.range' 912 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [991, 1021] := by
    as_aux_lemma => decide +kernel
  have block9 : (List.range' 1026 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [1098, 1124] := by
    as_aux_lemma => decide +kernel
  have block10 : (List.range' 1140 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [1142, 1146, 1228, 1238] := by
    as_aux_lemma => decide +kernel
  have block11 : (List.range' 1254 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [] := by
    as_aux_lemma => decide +kernel
  have block12 : (List.range' 1368 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [1417, 1440, 1478] := by
    as_aux_lemma => decide +kernel
  have block13 : (List.range' 1482 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [1562, 1572] := by
    as_aux_lemma => decide +kernel
  have block14 : (List.range' 1596 114).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [] := by
    as_aux_lemma => decide +kernel
  have block15 : (List.range' 1710 109).filter (fun u => decide (Templates.indexAt u ∈ selected)) = [1759, 1769, 1774] := by
    as_aux_lemma => decide +kernel
  have ordered : ([20, 25, 26, 28, 30, 62, 75, 76, 80, 83, 84, 86, 104] : List ℕ) ++
      ([114, 121, 137, 138, 140, 143, 145, 150, 154, 155, 159, 161, 189, 195, 211, 213] : List ℕ) ++
      ([233, 241, 248, 250, 260, 262, 265, 271, 283, 286, 290, 291, 295, 297, 334] : List ℕ) ++
      ([344, 361, 371, 388, 394, 406, 414, 423, 425, 427, 436, 442, 448, 453] : List ℕ) ++
      ([456, 457, 468, 522] : List ℕ) ++
      ([572, 577, 615, 638, 646, 669, 683] : List ℕ) ++
      ([693, 704, 709, 715, 716, 718, 750, 775, 782] : List ℕ) ++
      ([910] : List ℕ) ++
      ([991, 1021] : List ℕ) ++
      ([1098, 1124] : List ℕ) ++
      ([1142, 1146, 1228, 1238] : List ℕ) ++
      ([] : List ℕ) ++
      ([1417, 1440, 1478] : List ℕ) ++
      ([1562, 1572] : List ℕ) ++
      ([] : List ℕ) ++
      ([1759, 1769, 1774] : List ℕ) = placements := by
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

end Maths.SixSpeciesClassification.Hybrid.Coverage.SmallElevenSection
