import Maths.LotkaVolterraSurvivingWeights

/-! A reader can start here, without reconstructing any catalogue index.
The printed rational data below must be equal to the executable inputs. -/
open Maths.LotkaVolterraRelayReduction
open BoundaryWeightSearch BoundaryWeightSearch.Examples Catalogue.Sample2088412

theorem face_as_printed :
    source1Order = ![0,1,3,5,2] ∧ source1.target = {0,1,2,3} ∧
    face.A = ![![-1,0,16,0,0], ![8,-1,0,16,32], ![-32,0,-1,0,0],
               ![0,-1,0,-1,16], ![0,-16,0,0,-1]] ∧
    face.r = ![-1339,-1678,1693,797,174] ∧
    (face.reduce 0).r = ![-12390,44541,797,174] ∧
    source1.weight = ![1,513/8,16,327415/3188,0] ∧ chosen = ![1,1,1,2,0] := by
  decide +kernel

theorem line_as_printed (u : ℝ) :
    let x : Fin 2 → ℝ := ![u,0]
    let g := (lineModel.reduce 2).growth x
    g 0 = 0 ∧ g 1 = 1-u ∧ ∀ i, x i * g i = 0 := by
  dsimp only
  have a : (lineModel.reduce 2).A = ![![0,0],![-1,0]] := by decide +kernel
  have r : (lineModel.reduce 2).r = ![0,1] := by decide +kernel
  simp only [Model.growth, Maths.SixSpeciesClassification.ResidentMeanBridge.affineGrowth, a, r]
  refine ⟨?_,?_,?_⟩
  · simp [RationalConeSearch.cast, Fin.sum_univ_two]
  · simp [RationalConeSearch.cast, Fin.sum_univ_two, sub_eq_add_neg]
  · intro i
    fin_cases i <;> simp [RationalConeSearch.cast, Fin.sum_univ_two]

#print axioms face_as_printed
#print axioms line_as_printed
#print axioms Model.found_iff
#print axioms Model.found_sound
#print axioms Model.impossible_iff
#print axioms Model.zeroPivot_iff
#print axioms SchurWeights.Blocks.survives_iff_negative
#print axioms SchurWeights.Blocks.survives_iff_LP_infeasible
#print axioms Model.found_persistence
#print axioms all_five_searches
#print axioms printed_scores
#print axioms rescue_persistence
#print axioms Model.original_common
#print axioms JansenPermanence.jansen_common
