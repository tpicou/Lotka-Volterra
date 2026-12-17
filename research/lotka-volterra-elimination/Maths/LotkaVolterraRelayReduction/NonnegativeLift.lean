import Maths.LotkaVolterraRelayReduction.SchurFaceTransfer

/-! Inheritance of persistence weights by scalar Schur elimination at original speed. -/
namespace Maths.LotkaVolterraRelayReduction.NonnegativeLift
open CertifiedFace SchurFaceTransfer
open Maths.SixSpeciesClassification.ResidentMeanBridge

variable {n : ℕ} (D : Input (Fin (n+1))) (p : Fin (n+1)) (l : Fin n)

noncomputable def height (x : Fin n → ℝ) :=
  -((D.r p : ℝ) + ∑ j, (D.A p (p.succAbove j) : ℝ) * x j) / (D.A p p : ℝ)

noncomputable def point (x : Fin n → ℝ) : Fin (n+1) → ℝ := p.insertNth (height D p x) x

@[simp] theorem point_pivot (x : Fin n → ℝ) : point D p x p = height D p x := by simp [point]
@[simp] theorem point_keep (x : Fin n → ℝ) (j : Fin n) : point D p x (p.succAbove j) = x j := by
  simp [point]

theorem pivot_rate (hd : D.A p p ≠ 0) (x : Fin n → ℝ) : D.rate (point D p x) p = 0 := by
  unfold Input.rate affineGrowth
  rw [Fin.sum_univ_succAbove _ p]
  simp only [point_pivot, point_keep, height]
  field_simp [show (D.A p p : ℝ) ≠ 0 by exact_mod_cast hd]
  ring

theorem keep_rate (x : Fin n → ℝ) (i : Fin n) :
    D.rate (point D p x) (p.succAbove i) = (reduce D p l).rate x i := by
  unfold Input.rate affineGrowth
  rw [Fin.sum_univ_succAbove _ p]
  simp only [point_pivot, point_keep, height, reduce, Catalogue.schurA, Catalogue.schurR,
    Rat.cast_sub, Rat.cast_div, Rat.cast_mul, sub_mul, Finset.sum_sub_distrib]
  let c := (D.A (p.succAbove i) p : ℝ) / (D.A p p : ℝ)
  have h (j : Fin n) : (D.A (p.succAbove i) p : ℝ) * (D.A p (p.succAbove j) : ℝ) /
      (D.A p p : ℝ) * x j = c * ((D.A p (p.succAbove j) : ℝ) * x j) := by dsimp [c]; ring
  simp_rw [h]
  rw [← Finset.mul_sum]
  dsimp [c]
  ring

/-- Strictly positive coordinates specify the exact support. No isolation or
nonsingularity assumption is imposed on this equilibrium. -/
def OnSupport {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Input ι)
    (T : Finset ι) (x : ι → ℝ) : Prop :=
  (∀ i ∈ T, 0 < x i ∧ F.rate x i = 0) ∧ (∀ i ∉ T, x i = 0)

def NonnegativeLifts : Prop := ∀ T : Finset (Fin n), ¬ (reduce D p l).target ⊆ T →
  ∀ x, OnSupport (reduce D p l) T x → 0 ≤ height D p x

private theorem target_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Input ι)
    (w : ι → ℝ) (hw : w F.loser = 0) (x : ι → ℝ) :
    (∑ i : F.target, w i * F.rate x i) = ∑ i, w i * F.rate x i := by
  rw [Finset.sum_coe_sort F.target (fun i => w i * F.rate x i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ F.loser), hw]
  simp [Input.target]

/-- The same weights on retained targets certify every physical reduced
boundary equilibrium. A zero lift simply leaves the pivot out of its support. -/
theorem inherit_weights (hd : D.A p p ≠ 0) (hl : p.succAbove l = D.loser)
    (w : Fin (n+1) → ℝ) (hw : w D.loser = 0)
    (source : SelectivePersistence.FaceWeights (fun i j => (D.A i j : ℝ))
      (fun i => (D.r i : ℝ)) D.target (fun i => w i))
    (lifts : NonnegativeLifts D p l) :
    SelectivePersistence.FaceWeights (fun i j => ((reduce D p l).A i j : ℝ))
      (fun i => ((reduce D p l).r i : ℝ)) (reduce D p l).target
      (fun i => w (p.succAbove i)) := by
  classical
  intro T missing x resident outside
  let y := point D p x
  let U := Finset.univ.filter (fun i => 0 < y i)
  have kp (i : Fin n) : p.succAbove i ∈ U ↔ i ∈ T := by
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, y, point_keep]
    exact ⟨fun pos => by by_contra h; simp [outside i h] at pos, fun h => (resident i h).1⟩
  have srcMissing : ¬ D.target ⊆ U := by
    intro h; apply missing; intro i hi
    apply (kp i).mp (h ?_)
    have ne := (Finset.mem_erase.mp hi).1
    exact Finset.mem_erase.mpr ⟨fun e => ne (Fin.succAbove_right_injective (e.trans hl.symm)), Finset.mem_univ _⟩
  have yr (i) (hi : i ∈ U) : 0 < y i ∧ D.rate y i = 0 := by
    refine ⟨(Finset.mem_filter.mp hi).2, ?_⟩
    by_cases eq : i = p
    · simpa [eq, y] using pivot_rate D p hd x
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq eq
      rw [show y = point D p x from rfl, keep_rate D p l]
      exact (resident j ((kp j).mp hi)).2
  have yo (i) (hi : i ∉ U) : y i = 0 := by
    by_cases eq : i = p
    · subst i
      have z := lifts T missing x ⟨resident, outside⟩
      have neg : ¬ 0 < height D p x := by simpa [U, y] using hi
      simpa [y] using le_antisymm (le_of_not_gt neg) z
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq eq
      simpa [y] using outside j (fun h => hi ((kp j).mpr h))
  have positive := source U srcMissing y yr yo
  change 0 < ∑ i : D.target, w i * D.rate y i at positive
  rw [target_sum D w hw, Fin.sum_univ_succAbove _ p] at positive
  have hw' : (w ∘ p.succAbove) (reduce D p l).loser = 0 := by
    change w (p.succAbove l) = 0; rwa [hl]
  change 0 < ∑ i : (reduce D p l).target, (w ∘ p.succAbove) i * (reduce D p l).rate x i
  rw [target_sum _ _ hw']
  simpa only [y, pivot_rate D p hd, mul_zero, zero_add, keep_rate D p l, Function.comp_apply] using positive

open Filter RelayChain.BoxFlow in
/-- Uniform persistence on any reduced invariant box carrying its LV flow. -/
theorem target_persists (hd : D.A p p ≠ 0) (hl : p.succAbove l = D.loser)
    (w : Fin (n+1) → ℝ) (hw : w D.loser = 0) (pos : ∀ i ∈ D.target, 0 < w i)
    (source : SelectivePersistence.FaceWeights (fun i j => (D.A i j : ℝ))
      (fun i => (D.r i : ℝ)) D.target (fun i => w i))
    (lifts : NonnegativeLifts D p l) (nonempty : (reduce D p l).target.Nonempty)
    {U : Fin n → ℝ} (M : Model (reduce D p l).field U) :
    ∃ d > (0:ℝ), ∀ z : Box U, (∀ i ∈ (reduce D p l).target, 0 < z.val i) →
      ∀ᶠ t : ℝ in atTop, ∀ i ∈ (reduce D p l).target, d ≤ (M.flow t z).val i := by
  apply SelectivePersistence.box_persistence _ _ _ _ nonempty _
    _ (inherit_weights D p l hd hl w hw source lifts) M
  intro i
  apply pos _ (Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩)
  intro eq
  exact (Finset.mem_erase.mp i.property).1 (Fin.succAbove_right_injective (eq.trans hl.symm))

end Maths.LotkaVolterraRelayReduction.NonnegativeLift
