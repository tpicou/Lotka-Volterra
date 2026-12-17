import Maths.SixSpeciesClassification.Hybrid.FinalAssembly

open Filter Maths.Counterexample
open Maths.SixSpeciesClassification
open Maths.SixSpeciesClassification.Hybrid.Coverage
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem expandedClassification (A : Interaction) (hn : ∀ i, A i i < 0) :
    (∀ B : Interaction, (∀ i j, (B i j < 0 ↔ A i j < 0) ∧ (0 < B i j ↔ 0 < A i j)) →
    ∀ r : State, (∃ q : State, (∀ i, 0 < q i) ∧
       ∀ i, r i + ∑ j, B i j * q j = 0) →
    (∀ z : State, (∀ i, 0 < z i) → ∃ x : ℝ → State, x 0 = z ∧
      (∀ t ≥ 0, ∀ i, HasDerivAt (fun s => x s i)
        (x t i * (r i + ∑ j, B i j * x t j)) t) ∧ ∀ t ≥ 0, ∀ i, 0 < x t i) ∧
    ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧ ∀ x : ℝ → State, (∀ i, 0 < x 0 i) →
      (∀ t ≥ 0, ∀ i, HasDerivAt (fun s => x s i)
        (x t i * (r i + ∑ j, B i j * x t j)) t) →
      ∀ᶠ t : ℝ in atTop, ∀ i, lo ≤ x t i ∧ x t i ≤ hi) ↔
    (∀ {I : Type} [Fintype I] [Nonempty I] (v : I ↪ Fin 6) (p : Equiv.Perm I),
      (∀ i j, ∃ n : ℕ, p^[n] i = j) →
      (∀ i, v i ≠ v (p i) ∧ A (v (p i)) (v i) ≠ 0) →
      ∃! i, A (v (p i)) (v i) < 0) ∧
    (∀ s ∈ catalogue, ¬ ∃ e : Fin s.rows.length ↪ Fin 6, ∀ i j, i ≠ j →
      (0 < s.graph.matrix i j → 0 < A (e i) (e j)) ∧
      (s.graph.matrix i j < 0 → A (e i) (e j) < 0)) :=
  (ecological_iff_common A).symm.trans (FinalAssembly.classification A hn)

theorem expandedDeletion {A B : Interaction}
    (ha : ∀ i, A i i < 0) (hb : ∀ i, B i i < 0)
    (sub : ∀ i j, i ≠ j → (0 < B i j → 0 < A i j) ∧ (B i j < 0 → A i j < 0))
    (hp : Maths.LotkaVolterra.QualitativelyPermanent A) :
    Maths.LotkaVolterra.QualitativelyPermanent B :=
  (ecological_iff_common B).mp
    (FinalAssembly.edge_deletion ha hb sub ((ecological_iff_common A).mpr hp))

example : catalogue.map (fun s => (s.name, s.rows)) =
    [("M1".toList, ["-++00".toList, "--0+0".toList, "-0-00".toList, "000--".toList, "0+00-".toList]),
     ("M2".toList, ["-++00".toList, "0-++0".toList, "-0-00".toList, "000--".toList, "0+00-".toList]),
     ("M3".toList, ["-++00".toList, "0-00-".toList, "-0--0".toList, "00+-0".toList, "+000-".toList]),
     ("M4".toList, ["-0+00".toList, "0-++0".toList, "-0-++".toList, "0-0-0".toList, "00-0-".toList]),
     ("M1-out1-2-pos".toList, ["-++000".toList, "0-0+0-".toList, "-0-000".toList, "000--0".toList, "0+00-0".toList, "+0000-".toList]),
     ("M1-out1-2-neg".toList, ["-++000".toList, "0-0+0+".toList, "-0-000".toList, "000--0".toList, "0+00-0".toList, "-0000-".toList]),
     ("M1-out1-3-pos".toList, ["-++000".toList, "--0+00".toList, "00-00-".toList, "000--0".toList, "0+00-0".toList, "+0000-".toList]),
     ("M1-out1-3-neg".toList, ["-++000".toList, "--0+00".toList, "00-00+".toList, "000--0".toList, "0+00-0".toList, "-0000-".toList]),
     ("M1-out1-23-pos".toList, ["-++000".toList, "0-0+0-".toList, "00-00-".toList, "000--0".toList, "0+00-0".toList, "+0000-".toList]),
     ("M1-out1-23-neg".toList, ["-++000".toList, "0-0+0+".toList, "00-00+".toList, "000--0".toList, "0+00-0".toList, "-0000-".toList]),
     ("M1-in1-2-pos".toList, ["-0+00+".toList, "--0+00".toList, "-0-000".toList, "000--0".toList, "0+00-0".toList, "0+000-".toList]),
     ("M1-out2-5-pos".toList, ["-++000".toList, "--0+00".toList, "-0-000".toList, "000--0".toList, "0000-+".toList, "0+000-".toList]),
     ("M1-out2-15-pos".toList, ["-0+00+".toList, "--0+00".toList, "-0-000".toList, "000--0".toList, "0000-+".toList, "0+000-".toList]),
     ("M1-in2-4-pos".toList, ["-++000".toList, "--000+".toList, "-0-000".toList, "000--0".toList, "0+00-0".toList, "000+0-".toList]),
     ("M2-out1-3-pos".toList, ["-++000".toList, "0-++00".toList, "00-00-".toList, "000--0".toList, "0+00-0".toList, "+0000-".toList]),
     ("M2-out1-3-neg".toList, ["-++000".toList, "0-++00".toList, "00-00+".toList, "000--0".toList, "0+00-0".toList, "-0000-".toList]),
     ("M2-in1-2-pos".toList, ["-0+00+".toList, "0-++00".toList, "-0-000".toList, "000--0".toList, "0+00-0".toList, "0+000-".toList]),
     ("M2-out2-5-pos".toList, ["-++000".toList, "0-++00".toList, "-0-000".toList, "000--0".toList, "0000-+".toList, "0+000-".toList]),
     ("M2-out2-15-pos".toList, ["-0+00+".toList, "0-++00".toList, "-0-000".toList, "000--0".toList, "0000-+".toList, "0+000-".toList]),
     ("M2-in2-3-pos".toList, ["-++000".toList, "0-0+0+".toList, "-0-000".toList, "000--0".toList, "0+00-0".toList, "00+00-".toList]),
     ("M2-in2-4-pos".toList, ["-++000".toList, "0-+00+".toList, "-0-000".toList, "000--0".toList, "0+00-0".toList, "000+0-".toList]),
     ("M3-out1-3-pos".toList, ["-++000".toList, "0-00-0".toList, "00--0-".toList, "00+-00".toList, "+000-0".toList, "+0000-".toList]),
     ("M3-out1-3-neg".toList, ["-++000".toList, "0-00-0".toList, "00--0+".toList, "00+-00".toList, "+000-0".toList, "-0000-".toList]),
     ("M3-out1-5-pos".toList, ["-++000".toList, "0-00-0".toList, "-0--00".toList, "00+-00".toList, "0000-+".toList, "+0000-".toList]),
     ("M3-out1-35-pos".toList, ["-++000".toList, "0-00-0".toList, "00--0-".toList, "00+-00".toList, "0000-+".toList, "+0000-".toList]),
     ("M3-in1-2-pos".toList, ["-0+00+".toList, "0-00-0".toList, "-0--00".toList, "00+-00".toList, "+000-0".toList, "0+000-".toList]),
     ("M3-in1-3-pos".toList, ["-+000+".toList, "0-00-0".toList, "-0--00".toList, "00+-00".toList, "+000-0".toList, "00+00-".toList]),
     ("M3-out3-4-pos".toList, ["-++000".toList, "0-00-0".toList, "-0--00".toList, "000-0+".toList, "+000-0".toList, "00+00-".toList]),
     ("M3-out3-14-pos".toList, ["-+000+".toList, "0-00-0".toList, "-0--00".toList, "000-0+".toList, "+000-0".toList, "00+00-".toList]),
     ("M4-out1-3-pos".toList, ["-0+000".toList, "0-++00".toList, "00-++-".toList, "0-0-00".toList, "00-0-0".toList, "+0000-".toList]),
     ("M4-out2-4-pos".toList, ["-0+000".toList, "0-++00".toList, "-0-++0".toList, "000-0-".toList, "00-0-0".toList, "0+000-".toList]),
     ("M4-out2-4-neg".toList, ["-0+000".toList, "0-++00".toList, "-0-++0".toList, "000-0+".toList, "00-0-0".toList, "0-000-".toList]),
     ("M4-in2-3-pos".toList, ["-0+000".toList, "0-0+0+".toList, "-0-++0".toList, "0-0-00".toList, "00-0-0".toList, "00+00-".toList]),
     ("M4-in2-4-pos".toList, ["-0+000".toList, "0-+00+".toList, "-0-++0".toList, "0-0-00".toList, "00-0-0".toList, "000+0-".toList]),
     ("M4-out3-5-neg".toList, ["-0+000".toList, "0-++00".toList, "-0-++0".toList, "0-0-00".toList, "0000-+".toList, "00-00-".toList]),
     ("M4-out3-12-pos".toList, ["-0000+".toList, "0-0+0+".toList, "-0-++0".toList, "0-0-00".toList, "00-0-0".toList, "00+00-".toList]),
     ("M4-out3-25-pos".toList, ["-0+000".toList, "0-0+0+".toList, "-0-++0".toList, "0-0-00".toList, "0000--".toList, "00+00-".toList]),
     ("M4-out3-125-pos".toList, ["-0000+".toList, "0-0+0+".toList, "-0-++0".toList, "0-0-00".toList, "0000--".toList, "00+00-".toList]),
     ("M4-in3-4-pos".toList, ["-0+000".toList, "0-++00".toList, "-0-0++".toList, "0-0-00".toList, "00-0-0".toList, "000+0-".toList]),
     ("M4-in3-14-pos".toList, ["-0+000".toList, "0-++00".toList, "00-0++".toList, "0-0-00".toList, "00-0-0".toList, "-00+0-".toList]),
     ("M4-in3-45-pos".toList, ["-0+000".toList, "0-++00".toList, "-0-00+".toList, "0-0-00".toList, "00-0-0".toList, "000++-".toList]),
     ("N1".toList, ["-00++0".toList, "0-+00+".toList, "0--000".toList, "-00-00".toList, "-000-+".toList, "00+0--".toList]),
     ("N2".toList, ["-0000+".toList, "0-+0+0".toList, "00-++0".toList, "00--0+".toList, "0-00-0".toList, "-00-0-".toList]),
     ("T1".toList, ["-00+00".toList, "0-00+0".toList, "00-00-".toList, "-00-0+".toList, "0-0--0".toList, "00+0+-".toList]),
     ("T2".toList, ["-00-00".toList, "0-00-0".toList, "00-00+".toList, "+00-0+".toList, "0+0--0".toList, "00-0+-".toList]),
     ("F1".toList, ["-0000+".toList, "0-00-0".toList, "00-+0+".toList, "00--00".toList, "0+0+-0".toList, "-000+-".toList]),
     ("F2".toList, ["-0000-".toList, "0-000+".toList, "00-+0-".toList, "000-+0".toList, "+-0--0".toList, "00+0+-".toList]),
     ("C1".toList, ["-000-0".toList, "0-000-".toList, "00-00+".toList, "000--0".toList, "000+-+".toList, "++-00-".toList]),
     ("B1".toList, ["-0-000".toList, "0-00+-".toList, "+0-00+".toList, "0+0-+0".toList, "+00--0".toList, "0+0+0-".toList])] := by decide +kernel

#print axioms expandedClassification
#print axioms expandedDeletion
#print axioms Maths.SixSpeciesClassification.Hybrid.Coverage.FinalAssembly.classification
#print axioms Maths.SixSpeciesClassification.Hybrid.Coverage.FinalAssembly.criterion_suffices
#print axioms Maths.SixSpeciesClassification.Hybrid.Coverage.FinalAssembly.edge_deletion
#print axioms Maths.SixSpeciesClassification.Hybrid.Coverage.FinalAssembly.required
#print axioms Maths.SixSpeciesClassification.Hybrid.Coverage.FinalAssembly.end_to_end
#print axioms Maths.SixSpeciesClassification.Hybrid.Coverage.FinalAssembly.valid_rows
