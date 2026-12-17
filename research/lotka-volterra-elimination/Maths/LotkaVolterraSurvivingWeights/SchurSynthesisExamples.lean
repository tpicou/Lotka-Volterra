import Maths.LotkaVolterraSurvivingWeights.SchurWeightSynthesis
import Maths.LotkaVolterraSurvivingWeights.CatalogueWeightCounterexample
import Maths.LotkaVolterraSurvivingWeights.PermanenceContract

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

/-! An actual invariant box for the deletion, constructed independently of
the catalogue's reduced persistence weights. -/
open Filter RelayChain.BoxFlow

theorem printed_scores :
    dot (source1.weight ∘ (0 : Fin 5).succAbove) (face.reduce 0).r = 1 ∧
    dot (alteredWeight ∘ (0 : Fin 5).succAbove) (face.reduce 0).r = -2390 ∧
    dot (chosen ∘ (0 : Fin 5).succAbove) (face.reduce 0).r = 33745 := by
  decide +kernel

/-- All the data, including the order of the retained targets, refer to the
same four-dimensional system used for the executable search. -/
theorem printed_reduction :
    (face.reduce 0).A = reduced1.A ∧ (face.reduce 0).r = reduced1.r ∧
    Model.retained source1.target 0 = reduced1.target ∧
    reduced1.target = {0,1,2} ∧ reduced1.cap = ![14928841/171,5006/57,3598,175] := by
  decide +kernel

/-- From the computed weight to selective persistence. Only the inward cap
check is taken from the reduced packet. No trajectory is supplied. -/
theorem rescue_persistence :
    face.search source1.target 0 = .found chosen ∧
    Nonempty (RelayChain.BoxFlow.Model reduced1.field reduced1.upper) ∧
    ∀ M : RelayChain.BoxFlow.Model reduced1.field reduced1.upper,
      ∃ d > (0 : ℝ), ∀ z : Box reduced1.upper, (∀ i ∈ reduced1.target, 0 < z.val i) →
        ∀ᶠ t : ℝ in atTop, ∀ i ∈ reduced1.target, d ≤ (M.flow t z).val i := by
  refine ⟨catalogue_rescue, reduced1.model_of_caps (by decide +kernel), ?_⟩
  intro M
  let w := cast chosen ∘ (0 : Fin 5).succAbove
  have sg : Signs reduced1.target w := by
    rw [← printed_reduction.2.2.1]
    have h := catalogue_common.1
    constructor
    · intro i hi
      exact h.1 _ (Finset.mem_filter.mp hi).2
    · intro i hi
      exact h.2 _ (fun hp => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩))
  have cert : Certificate (Maths.SixSpeciesClassification.ResidentMeanBridge.affineGrowth
      (fun i j => (reduced1.A i j : ℝ)) (cast reduced1.r)) reduced1.target w := by
    rw [← printed_reduction.1, ← printed_reduction.2.1, ← printed_reduction.2.2.1]
    exact catalogue_common.2.2
  exact SelectivePersistence.box_persistence _ _ _ reduced1.target (by decide +kernel)
    (fun i => w i) (fun i => sg.1 _ i.property)
    (JansenPermanence.faceWeights_of_certificate _ _ _ _ sg.2 cert) M

end Maths.LotkaVolterraRelayReduction.BoundaryWeightSearch.Examples

namespace Maths.LotkaVolterraRelayReduction.BoundaryWeightSearch.Model
open RationalConeSearch Filter

/-- With no deletion, the executable search directly supplies the premise
of the ecological permanence theorem for every nonnegative initial state. -/
theorem original_common {n : ℕ} [Nonempty (Fin n)] (M : Model n) {q : Vec n}
    (out : M.original Finset.univ = some q)
    (global : ∀ y : Space n, (∀ i, 0 ≤ y i) → ∃ x,
      JansenPermanence.Trajectory (fun i j => (M.A i j : ℝ)) (cast M.r) x ∧ x 0 = y)
    (B : ℝ) (hB : 0 ≤ B) (bounded : ∀ x, JansenPermanence.Trajectory
      (fun i j => (M.A i j : ℝ)) (cast M.r) x → (∀ i, 0 ≤ x 0 i) →
      ∀ᶠ t : ℝ in atTop, ∀ i, x t i ≤ B) :
    Maths.LotkaVolterra.Permanent (fun i j => (M.A i j : ℝ)) (cast M.r) := by
  obtain ⟨sg,cert⟩ := M.original_sound _ out
  apply JansenPermanence.jansen_common _ _ (cast q)
    (fun i => (sg.1 i (Finset.mem_univ _)).le) _ global B hB bounded
  rintro x hn ⟨i,hi⟩ eq
  exact cert x hn ⟨i,Finset.mem_univ _,hi⟩ eq

end Maths.LotkaVolterraRelayReduction.BoundaryWeightSearch.Model
