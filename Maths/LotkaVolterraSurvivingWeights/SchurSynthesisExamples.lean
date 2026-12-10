import Maths.LotkaVolterraSurvivingWeights.SchurWeightSynthesis
import Maths.LotkaVolterraSurvivingWeights.CatalogueWeightCounterexample

/-! A failed catalogue weighting is rescued from the original coefficients.
A separate singular-support control has no real common weight. -/
namespace Maths.LotkaVolterraRelayReduction.BoundaryWeightSearch.Examples
open RationalConeSearch SchurWeights Catalogue.Sample2088412
set_option maxHeartbeats 0
set_option maxRecDepth 200000

/-- First connecting face of catalogue model 2088412, in its published face order. -/
def face : Model 5 := ⟨source1.A,source1.r⟩
def chosen : Vec 5 := ![1,1,1,2,0]

theorem catalogue_rescue : face.search source1.target 0 = .found chosen := by decide +kernel

theorem all_five_searches : ∀ p : Fin 5, face.search source1.target p = .found chosen := by
  decide +kernel

theorem catalogue_common : face.Common source1.target 0 (cast chosen) :=
  (face.found_sound _ _ catalogue_rescue).2

theorem rescued_origin :
    dot (chosen ∘ (0 : Fin 5).succAbove) (face.reduce 0).r = 33745 := by decide +kernel

/-- The supplied weighting is eligible in the source under the same definition as the search. -/
theorem supplied_works_before :
    Signs source1.target (cast alteredWeight) ∧ Certificate face.growth source1.target (cast alteredWeight) :=
  (face.original_iff _ _).1 ((accepts_iff _ _).1 (by decide +kernel))

/-- The previously supplied weighting really fails on this same deletion. -/
theorem supplied_fails_here : ¬ face.Common source1.target 0 (cast alteredWeight) := by
  intro common
  have failed := common.2.2 (fun _ => 0) (by simp) (by exact ⟨0,by decide +kernel,rfl⟩) (by simp)
  have score : (∑ i : Fin 4, alteredWeight ((0 : Fin 5).succAbove i) * (face.reduce 0).r i) = -2390 := by
    decide +kernel
  have actual : (∑ i : Fin 4, (alteredWeight ((0 : Fin 5).succAbove i) : ℝ) * ((face.reduce 0).r i : ℝ)) = -2390 := by
    exact_mod_cast score
  simp only [Model.growth,Maths.SixSpeciesClassification.ResidentMeanBridge.affineGrowth,
    mul_zero,Finset.sum_const_zero,add_zero,Function.comp_apply,RationalConeSearch.cast] at failed
  linarith

/-- Species 1 has identically zero growth. Species 2 grows at 1+z and the
pivot nullcline is z=-u, leaving growth 1-u along an unbounded face. -/
def lineModel : Model 3 := ⟨![![0,0,0],![0,0,1],![-1,0,-1]],![0,1,0]⟩
def target : Finset (Fin 3) := {1}

theorem line_source :
    lineModel.original target = some ![0,1,0] := by decide +kernel
theorem line_rejected :
    lineModel.search target 2 = .impossible := by decide +kernel
theorem line_no_real_weights : ¬ ∃ w : Space 3, lineModel.Common target 2 w :=
  ((lineModel.impossible_iff _ _).1 line_rejected).2
theorem zero_pivot : lineModel.search target 0 = .zeroPivot := by decide +kernel

/-- This feasible cone has no small-grid solution, forcing the complete branch. -/
theorem outside_small_grid :
    solve ([⟨![1,0],true⟩,⟨![-3,1],true⟩] : List (Cut 2)) = some ![1,4] := by decide +kernel

end Maths.LotkaVolterraRelayReduction.BoundaryWeightSearch.Examples
