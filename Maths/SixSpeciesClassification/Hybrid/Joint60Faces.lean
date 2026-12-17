import Maths.SixSpeciesClassification.Hybrid.Joint60Raw
import Maths.SixSpeciesClassification.CondensedReturnMixture

/-! Apply the two scalar exclusions directly to the original weighted
formal faces. The two remaining conditions concern only positive-mass
masks and the signs of absent species at those masks. -/
namespace Maths.SixSpeciesClassification.Hybrid.Joint60Faces
open Maths.Counterexample CondensedReturns ProfileAFormalFaces
open ProfileAUVWMixtures (Mask resident)
open FamilyFaceGeometry (cell)
open CondensedFacetTransport (Realizes)
open Joint60Support (Row total)
open Joint60Support.Row
open Joint60Raw (RawTable key support invaders entry)

set_option maxHeartbeats 4000000

def mask (swap : Bool) (s : Row) : Mask :=
  ⟨support swap s, by cases swap <;> cases s <;> decide +kernel⟩

def masks (swap : Bool) : Finset Mask :=
  {mask swap U, mask swap V, mask swap R, mask swap S, mask swap L,
   mask swap M, mask swap W, mask swap N}

private theorem listed (swap : Bool) (s : Row) : mask swap s ∈ masks swap := by
  cases swap <;> cases s <;> decide +kernel

variable {swap : Bool} {σ : Equiv.Perm (Fin 6)} {Q : Interaction} {r : State}

/-- The table sum uses every mask in the support exactly once. No
assumption about signs at masks of zero mass enters this identity. -/
theorem restrict_sum {w : Mask → ℝ} (nonneg : ∀ s, 0 ≤ w s)
    (inside : ∀ s, 0 < w s → ∃ j, mask swap j = s) (f : Mask → ℝ) :
    (∑ s, w s * f s) = total (fun j => w (mask swap j) * f (mask swap j)) := by
  have eq : (∑ s ∈ masks swap, w s * f s) = ∑ s, w s * f s := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro s _ absent
    have z : w s = 0 := by
      rcases (nonneg s).eq_or_lt with h | h
      · exact h.symm
      obtain ⟨j, rfl⟩ := inside s h
      exact (absent (listed swap j)).elim
    rw [z, zero_mul]
  rw [← eq, masks]
  rw [Finset.sum_insert (by cases swap <;> decide +kernel),
      Finset.sum_insert (by cases swap <;> decide +kernel),
      Finset.sum_insert (by cases swap <;> decide +kernel),
      Finset.sum_insert (by cases swap <;> decide +kernel),
      Finset.sum_insert (by cases swap <;> decide +kernel),
      Finset.sum_insert (by cases swap <;> decide +kernel),
      Finset.sum_insert (by cases swap <;> decide +kernel),
      Finset.sum_singleton]
  simp only [total, add_assoc]

noncomputable section

def population (σ : Equiv.Perm (Fin 6)) (Q : Interaction) (r : State) (s : Mask) : State :=
  fun i => formalFace Q r (cell ((encode σ).symm s)) (σ i)

theorem growth (σ : Equiv.Perm (Fin 6)) (Q : Interaction) (r : State)
    (s : Mask) (i : Fin 6) :
    perCapita (relabel σ Q) (r ∘ σ) (population σ Q r s) i =
      formalRate Q r (cell ((encode σ).symm s)) (σ i) := by
  exact congrArg (r (σ i) + ·) (Equiv.sum_comp σ
    (fun j => Q (σ i) j * formalFace Q r (cell ((encode σ).symm s)) j))

/-- All species, populations and rates are pulled back by the same
permutation. The weights are those of the extracted face law. -/
theorem table (v : WeightedFaces σ Q r)
    (inside : ∀ s, 0 < v.w s → ∃ j, mask swap j = s)
    (agree : ∀ j, 0 < v.w (mask swap j) → ∀ i, resident (mask swap j) i = false →
      (positive σ Q r (mask swap j) i ↔ (invaders swap j).testBit i.val = true)) :
    RawTable swap (relabel σ Q) (r ∘ σ) (fun j => v.w (mask swap j))
      (fun j => population σ Q r (mask swap j)) where
  nonneg := fun j => v.nonneg (mask swap j)
  occupied := by
    obtain ⟨s,hs⟩ := SaturatedCompensation.exists_positive_weight_of_sum_pos v.w
      (by rw [v.mass]; exact zero_lt_one)
    obtain ⟨j,rfl⟩ := inside s hs
    exact ⟨j,hs⟩
  rows := by
    intro j hj i
    have mem := mem_display σ (mask swap j) i
    rw [growth, entry]
    by_cases hr : resident (mask swap j) i = true
    · rw [ite_eq_left (show (support swap j).testBit i.val = true from hr)]
      exact ⟨v.physical _ hj (σ i) (mem.mpr hr), v.resident_zero _ hj i hr⟩
    · rw [ite_eq_right (show (support swap j).testBit i.val ≠ true from hr)]
      have z : population σ Q r (mask swap j) i = 0 :=
        formalFace_absent _ _ _ _ (mt mem.mp hr)
      have bit := agree j hj i (Bool.eq_false_iff.mpr hr)
      split
      · rename_i yes
        exact ⟨z, bit.mpr yes⟩
      · rename_i no
        exact ⟨z, le_of_not_gt (mt bit.mp no)⟩
  mean := by
    intro i
    have cut := restrict_sum v.nonneg inside
      (fun s => formalRate Q r (cell ((encode σ).symm s)) (σ i))
    simpa only [growth] using cut.symm.trans_le (v.saturated i)

/-- Exclusion for the original face law at either listed sign pattern.
The proof needs no assumption of a joint zero mean on any edge. -/
theorem excludes (h : Realizes (key swap).1 (key swap).2 (relabel σ Q))
    (v : WeightedFaces σ Q r)
    (inside : ∀ s, 0 < v.w s → ∃ j, mask swap j = s)
    (agree : ∀ j, 0 < v.w (mask swap j) → ∀ i, resident (mask swap j) i = false →
      (positive σ Q r (mask swap j) i ↔ (invaders swap j).testBit i.val = true)) :
    False := Joint60Raw.excludes h (table v inside agree)

open Lean Elab Command in
run_cmd do
  for decl in #[``restrict_sum, ``growth, ``table, ``excludes] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Joint60Faces
