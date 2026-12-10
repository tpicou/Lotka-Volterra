import Maths.LotkaVolterraRelayReduction.CycleNonpermanence
import Maths.SixSpeciesClassification.CatalogueWitnesses
import Maths.SixSpeciesClassification.PermanenceContract

namespace Maths.SixSpeciesClassification.CatalogueSourceCycles
open Maths.Counterexample Maths.LotkaVolterraRelayReduction.Catalogue

private def point : Fin 7 → Fin 6 → ℚ :=
  ![![53,10,14,57,15,51], ![39,41,17,17,9,8], ![56,59,63,38,46,38],
    ![23,43,8,13,40,25], ![42,56,11,59,31,63],
    ![7164264053/139466753,1267302146/139466753,3990380686/139466753,
      6860763133/139466753,2629313631/139466753,6725020733/139466753],
    ![23,43,8,13,40,25]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem equilibria : ∀ k i, 0 < point k i ∧
    (catalogueModel k).source.r i + ∑ j, (catalogueModel k).source.A i j * point k j = 0 := by
  decide +kernel

/-- The five original enlarged sign patterns and the two pruned patterns
all have a failing realization with a certified positive equilibrium. -/
theorem source_failures (k : Fin 7) :
    ¬ Maths.LotkaVolterra.QualitativelyPermanent (fun i j => ((catalogueModel k).source.A i j : ℝ)) := by
  intro h
  apply Maths.LotkaVolterraRelayReduction.CertifiedCycle.Geometry.not_permanent_of_cycle
    (by decide) (all_seven k).2.1
  apply h _ (fun _ _ => ⟨Iff.rfl,Iff.rfl⟩)
  refine ⟨fun i => (point k i : ℝ), fun i => by
    change 0 < (point k i : ℝ)
    exact_mod_cast (equilibria k i).1, fun i => ?_⟩
  unfold Maths.LotkaVolterra.growth
  dsimp only
  exact_mod_cast (equilibria k i).2

private def rowIndex (s : Seed) : Fin 7 := if s.name = "N1".toList then 5 else 6

set_option maxRecDepth 32768 in
private theorem exact_rows : ∀ s ∈ catalogue, s.name = "N1".toList ∨ s.name = "N2".toList →
    ∀ i j : Fin 6, let a := (catalogueModel (rowIndex s)).source.A i j
      (a < 0 ↔ s.integerEntry i j < 0) ∧ (0 < a ↔ 0 < s.integerEntry i j) := by decide +kernel

/-- The actual N1 and N2 rows, including zero entries. -/
theorem named_source_failures {s : Seed} (hs : s ∈ catalogue)
    (name : s.name = "N1".toList ∨ s.name = "N2".toList) :
    ¬ Maths.LotkaVolterra.QualitativelyPermanent (fun i j : Fin 6 => (s.integerEntry i j : ℝ)) := by
  intro h
  apply source_failures (rowIndex s)
  intro B signs r eq
  apply h B _ r eq
  intro i j
  have S := exact_rows s hs name i j
  constructor
  · apply (signs i j).1.trans
    change (((catalogueModel (rowIndex s)).source.A i j : ℚ) : ℝ) < 0 ↔ (s.integerEntry i j : ℝ) < 0
    exact_mod_cast S.1
  · apply (signs i j).2.trans
    change 0 < (((catalogueModel (rowIndex s)).source.A i j : ℚ) : ℝ) ↔ 0 < (s.integerEntry i j : ℝ)
    exact_mod_cast S.2

private def embeddedName : Fin 5 → List Char :=
  !["N1".toList,"N1".toList,"N2".toList,"N2".toList,"N1".toList]

private def location : Fin 5 → Fin 6 → Fin 6 :=
  ![id,id,![0,1,2,3,5,4],id,![0,1,5,2,4,3]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
/-- A strict signed containment for every enlarged source, checked against
the TSV. The extra interaction is an off-diagonal zero of the seed. -/
theorem five_proper_hosts : ∀ (k : Fin 5), ∃ s ∈ catalogue, s.name = embeddedName k ∧
    s.rows.length = 6 ∧ Function.Injective (location k) ∧
    (∀ i j : Fin 6, let a := (catalogueModel (k.castLE (by decide))).source.A (location k i) (location k j)
      (s.integerEntry i j < 0 → a < 0) ∧ (0 < s.integerEntry i j → 0 < a)) ∧
    ∃ i j : Fin 6, i ≠ j ∧ s.integerEntry i j = 0 ∧
      (catalogueModel (k.castLE (by decide))).source.A (location k i) (location k j) ≠ 0 := by
  decide +kernel

end Maths.SixSpeciesClassification.CatalogueSourceCycles
