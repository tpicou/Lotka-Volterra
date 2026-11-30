import Maths.SixSpeciesClassification.TerminalTrap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Data.Fintype.Powerset

/-! The population ODE preserves each exact support at finite times.
Cells remain measurable subsets of the original ambient space; they are
not assumed compact. These lemmas require neither invariant measures nor
ergodicity. They supply exact preimage equality for finite conditioning. -/
open Set
namespace Maths.SixSpeciesClassification.PopulationSupport
noncomputable section

variable {ι X : Type*} [Fintype ι] [DecidableEq ι]

def cell (v : ι → X → ℝ) (S : Finset ι) : Set X :=
  {x | ∀ i, (i ∈ S ↔ 0 < v i x)}

def support (v : ι → X → ℝ) (x : X) : Finset ι :=
  Finset.univ.filter (fun i => 0 < v i x)

omit [DecidableEq ι] in
theorem mem_support (v : ι → X → ℝ) (x : X) (i : ι) :
    i ∈ support v x ↔ 0 < v i x := by simp [support]

omit [DecidableEq ι] in
theorem mem_cell_support (v : ι → X → ℝ) (x : X) : x ∈ cell v (support v x) := by
  intro i
  exact mem_support v x i

omit [DecidableEq ι] in
theorem cell_eq_support (v : ι → X → ℝ) (S : Finset ι) (x : X) :
    x ∈ cell v S ↔ support v x = S := by
  constructor
  · intro hx
    ext i
    exact (mem_support v x i).trans (hx i).symm
  · rintro rfl
    exact mem_cell_support v x

omit [DecidableEq ι] in
theorem cells_disjoint (v : ι → X → ℝ) {S T : Finset ι} (h : S ≠ T) :
    Disjoint (cell v S) (cell v T) := by
  rw [Set.disjoint_left]
  intro x hx hy
  exact h ((cell_eq_support v S x).mp hx |>.symm.trans ((cell_eq_support v T x).mp hy))

omit [DecidableEq ι] in
theorem cells_cover (v : ι → X → ℝ) : (⋃ S : Finset ι, cell v S) = univ := by
  apply Set.eq_univ_of_forall
  intro x
  exact Set.mem_iUnion.mpr ⟨support v x, mem_cell_support v x⟩

theorem measurable_cell [MeasurableSpace X] (v : ι → X → ℝ)
    (hv : ∀ i, Measurable (v i)) (S : Finset ι) : MeasurableSet (cell v S) := by
  have heq : cell v S = ⋂ i, if i ∈ S then {x | 0 < v i x} else {x | ¬ 0 < v i x} := by
    ext x
    simp only [cell, Set.mem_ofPred_eq, Set.mem_iInter]
    apply forall_congr'
    intro i
    split_ifs <;> simp_all
  rw [heq]
  apply MeasurableSet.iInter
  intro i
  split_ifs
  · exact measurableSet_lt measurable_const (hv i)
  · exact (measurableSet_lt measurable_const (hv i)).compl

omit [Fintype ι] [DecidableEq ι] in
theorem population_on_cell (v : ι → X → ℝ) (hv : ∀ i x, 0 ≤ v i x)
    {S : Finset ι} {x : X} (hx : x ∈ cell v S) (i : ι) :
    (i ∈ S → 0 < v i x) ∧ (i ∉ S → v i x = 0) := by
  constructor
  · exact (hx i).mp
  · intro hi
    exact le_antisymm (le_of_not_gt (fun hp => hi ((hx i).mpr hp))) (hv i x)

variable [TopologicalSpace X]

omit [Fintype ι] [DecidableEq ι] in
theorem coordinate_formula (F : ℝ → X → X)
    (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (v g : ι → X → ℝ) (hv : ∀ i, Continuous (v i)) (hg : ∀ i, Continuous (g i))
    (hode : ∀ i x, ∀ t ∈ Ioo (0:ℝ) 1,
      HasDerivAt (fun s => v i (F s x)) (v i (F t x)*g i (F t x)) t)
    (i : ι) (x : X) (T : ℝ) (hT : T ∈ Icc (0:ℝ) 1) :
    v i (F T x) = v i x * Real.exp (∫ t in (0:ℝ)..T, g i (F t x)) := by
  have hpath : Continuous (fun t => F t x) := hF.comp (continuous_id.prodMk continuous_const)
  have heq := TerminalTrap.coordinate_evolution (fun t => v i (F t x))
    (fun t => g i (F t x)) ((hv i).comp hpath) ((hg i).comp hpath) hT.1 (by
      intro t ht
      exact hode i x t ⟨ht.1, lt_of_lt_of_le ht.2 hT.2⟩)
  simpa only [h0] using heq

omit [Fintype ι] [DecidableEq ι] in
theorem population_positive_iff (F : ℝ → X → X)
    (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (v g : ι → X → ℝ) (hv : ∀ i, Continuous (v i)) (hg : ∀ i, Continuous (g i))
    (hode : ∀ i x, ∀ t ∈ Ioo (0:ℝ) 1,
      HasDerivAt (fun s => v i (F s x)) (v i (F t x)*g i (F t x)) t)
    (i : ι) (x : X) (T : ℝ) (hT : T ∈ Icc (0:ℝ) 1) :
    0 < v i (F T x) ↔ 0 < v i x := by
  rw [coordinate_formula F hF h0 v g hv hg hode i x T hT]
  exact mul_pos_iff_of_pos_right (Real.exp_pos _)

omit [Fintype ι] [DecidableEq ι] in
theorem population_zero_iff (F : ℝ → X → X)
    (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (v g : ι → X → ℝ) (hv : ∀ i, Continuous (v i)) (hg : ∀ i, Continuous (g i))
    (hode : ∀ i x, ∀ t ∈ Ioo (0:ℝ) 1,
      HasDerivAt (fun s => v i (F s x)) (v i (F t x)*g i (F t x)) t)
    (i : ι) (x : X) (T : ℝ) (hT : T ∈ Icc (0:ℝ) 1) :
    v i (F T x) = 0 ↔ v i x = 0 := by
  rw [coordinate_formula F hF h0 v g hv hg hode i x T hT]
  simp only [mul_eq_zero, Real.exp_ne_zero, or_false]

omit [Fintype ι] [DecidableEq ι] in
theorem cell_preimage (F : ℝ → X → X)
    (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (v g : ι → X → ℝ) (hv : ∀ i, Continuous (v i)) (hg : ∀ i, Continuous (g i))
    (hode : ∀ i x, ∀ t ∈ Ioo (0:ℝ) 1,
      HasDerivAt (fun s => v i (F s x)) (v i (F t x)*g i (F t x)) t)
    (S : Finset ι) (T : ℝ) (hT : T ∈ Icc (0:ℝ) 1) :
    (F T) ⁻¹' cell v S = cell v S := by
  ext x
  change (∀ i, i ∈ S ↔ 0 < v i (F T x)) ↔ ∀ i, i ∈ S ↔ 0 < v i x
  simp_rw [population_positive_iff F hF h0 v g hv hg hode _ x T hT]

end
end Maths.SixSpeciesClassification.PopulationSupport
