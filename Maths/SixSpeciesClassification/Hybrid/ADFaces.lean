-- The A coordinate at H is absent, with its formal growth unrestricted.
import Maths.SixSpeciesClassification.Hybrid.ADRaw
import Maths.SixSpeciesClassification.Hybrid.Joint60Faces

/-! Project the weighted formal faces onto the seven supports.
All omitted terms have weight zero, including any off-table masks. -/
namespace Maths.SixSpeciesClassification.Hybrid.AD.Faces
open Maths.Counterexample CondensedReturns ProfileAFormalFaces
open ProfileAUVWMixtures (Mask resident)
open CondensedFacetTransport (Realizes)
open Joint60Support (Species)
open Joint60Support.Species Row
open Raw (Point index key RawTable)
open Joint60Faces (population)

set_option maxHeartbeats 12000000

def mask : Point → Row → Mask
  | .p1442, U => 37
  | .p1442, V => 44
  | .p1442, R => 26
  | .p1442, S => 27
  | .p1442, L => 28
  | .p1442, H => 50
  | .p1442, J => 54
  | .p1743, U => 35
  | .p1743, V => 38
  | .p1743, R => 28
  | .p1743, S => 29
  | .p1743, L => 14
  | .p1743, H => 56
  | .p1743, J => 58

theorem marks (l : Point) (s : Row) (i : Species) :
    resident (mask l s) (index l i) = decide (cell s i = .resident) := by
  cases l <;> cases s <;> cases i <;> decide +kernel

def masks (l : Point) : Finset Mask :=
  {mask l U, mask l V, mask l R, mask l S, mask l L,
   mask l H, mask l J}

private theorem listed (l : Point) (s : Row) : mask l s ∈ masks l := by
  cases l <;> cases s <;> decide +kernel

/-- Every mask of positive mass occurs once. Zero-mass masks outside
the list contribute zero for any choice of formal rate. -/
theorem restrict_sum {l : Point} {w : Mask → ℝ} (nonneg : ∀ s, 0 ≤ w s)
    (inside : ∀ s, 0 < w s → ∃ j, mask l j = s) (f : Mask → ℝ) :
    (∑ s, w s * f s) = total (fun j => w (mask l j) * f (mask l j)) := by
  have eq : (∑ s ∈ masks l, w s * f s) = ∑ s, w s * f s := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro s _ absent
    have z : w s = 0 := by
      rcases (nonneg s).eq_or_lt with h | h
      · exact h.symm
      obtain ⟨j, rfl⟩ := inside s h
      exact (absent (listed l j)).elim
    rw [z, zero_mul]
  rw [← eq, masks]
  rw [Finset.sum_insert (by cases l <;> decide +kernel),
      Finset.sum_insert (by cases l <;> decide +kernel),
      Finset.sum_insert (by cases l <;> decide +kernel),
      Finset.sum_insert (by cases l <;> decide +kernel),
      Finset.sum_insert (by cases l <;> decide +kernel),
      Finset.sum_insert (by cases l <;> decide +kernel),
      Finset.sum_singleton]
  simp only [total, add_assoc]

def Signs (a : Role) (P : Prop) : Prop :=
  match a with
  | .up => P
  | .weak => ¬P
  | .resident | .absent => True

noncomputable section

variable {pt : Point} {σ : Equiv.Perm (Fin 6)} {Q : Interaction} {r : State}

structure Compatible (pt : Point) (v : WeightedFaces σ Q r) : Prop where
  inside : ∀ s, 0 < v.w s → ∃ j, mask pt j = s
  signs : ∀ j, 0 < v.w (mask pt j) → ∀ i,
    Signs (cell j i) (positive σ Q r (mask pt j) (index pt i))

theorem read (v : WeightedFaces σ Q r) (s : Mask) (hs : 0 < v.w s)
    (i : Fin 6) (a : Role) (hr : resident s i = decide (a = .resident))
    (sign : Signs a (positive σ Q r s i)) :
    Fits (population σ Q r s i) (perCapita (relabel σ Q) (r ∘ σ) (population σ Q r s) i) a := by
  have mem := mem_display σ s i
  have zero (h : resident s i = false) : population σ Q r s i = 0 :=
    formalFace_absent _ _ _ _ (mt mem.mp (Bool.eq_false_iff.mp h))
  rw [Joint60Faces.growth]
  cases a with
  | resident =>
    have res : resident s i = true := by simpa using hr
    exact ⟨v.physical _ hs (σ i) (mem.mpr res), v.resident_zero _ hs i res⟩
  | up => exact ⟨zero (by simpa using hr), sign⟩
  | weak => exact ⟨zero (by simpa using hr), le_of_not_gt sign⟩
  | absent => exact zero (by simpa using hr)

theorem table (v : WeightedFaces σ Q r) (hyp : Compatible pt v) :
    RawTable pt (relabel σ Q) (r ∘ σ) (fun j => v.w (mask pt j))
      (fun j => population σ Q r (mask pt j)) where
  nonneg := fun j => v.nonneg (mask pt j)
  occupied := by
    obtain ⟨s,hs⟩ := SaturatedCompensation.exists_positive_weight_of_sum_pos v.w
      (by rw [v.mass]; exact zero_lt_one)
    obtain ⟨j,rfl⟩ := hyp.inside s hs
    exact ⟨j,hs⟩
  rows := by
    intro j hj i
    exact read v (mask pt j) hj (index pt i) (cell j i)
      (marks pt j i) (hyp.signs j hj i)
  mean := by
    intro i
    have cut := restrict_sum (l := pt) v.nonneg hyp.inside
      (fun s => formalRate Q r (FamilyFaceGeometry.cell ((encode σ).symm s)) (σ i))
    simpa only [Joint60Faces.growth] using cut.symm.trans_le (v.saturated i)


open Lean Elab Command in
run_cmd do
  for decl in #[``marks, ``restrict_sum, ``read, ``table] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.AD.Faces
