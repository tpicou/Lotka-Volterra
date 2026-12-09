import Maths.LotkaVolterraRelayReduction.NonnegativeLift

namespace Maths.LotkaVolterraRelayReduction.NonnegativeLift
open CertifiedFace SchurFaceTransfer CertifiedCycle

variable {n : ℕ} (D : Input (Fin (n+1))) (p : Fin (n+1)) (F : Input (Fin n))

/-- The reduced packet may supply its own invariant box and loss row. -/
def Matches : Prop :=
  D.A p p ≠ 0 ∧ p.succAbove F.loser = D.loser ∧
  (∀ i j, F.A i j = (reduce D p F.loser).A i j) ∧ (∀ i, F.r i = (reduce D p F.loser).r i)

instance : Decidable (Matches D p F) := by unfold Matches; infer_instance

theorem conditions_of_lifts (ok : D.Valid) (matchFace : Matches D p F)
    (aux : F.Auxiliary) (lifts : NonnegativeLifts D p F.loser) : F.Conditions := by
  let R := reduce D p F.loser
  have hw := inherit_weights D p F.loser matchFace.1 matchFace.2.1 (fun i => (D.weight i : ℝ))
    (by simp [ok.2.2.1]) (D.face_weights ok) lifts
  refine ⟨aux.1, aux.2.1, aux.2.2.1, aux.2.2.2.1, aux.2.2.2.2,
    fun i => (D.weight (p.succAbove i) : ℝ), ?_, ?_⟩
  · intro i
    apply Rat.cast_pos.mpr (ok.2.2.2.1 _ ?_)
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_univ _⟩
    intro eq
    exact (Finset.mem_erase.mp i.property).1 (Fin.succAbove_right_injective (eq.trans matchFace.2.1.symm))
  · have ha : F.A = R.A := funext fun i => funext fun j => matchFace.2.2.1 i j
    have hr : F.r = R.r := funext matchFace.2.2.2
    rw [ha, hr]
    exact hw

variable {N M K : ℕ} [NeZero K] [NeZero N] [NeZero M]
variable (S : Packet N (n+1) K) (R : Packet M n K) (pivot : Fin N) (keep : Fin M → Fin N)
variable (slot : Fin K → Fin (n+1))

/-- Finite checks identify the pivot and the retained species on each edge. -/
def FaceChecks : Prop := ∀ a, (S.face a).order (slot a) = pivot ∧
  (∀ i, keep ((R.face a).order i) = (S.face a).order ((slot a).succAbove i)) ∧
  Matches (S.face a).data (slot a) (R.face a).data ∧
  (R.face a).data.Auxiliary ∧ (R.face a).source.Valid ∧ (R.face a).target.Valid

instance : Decidable (FaceChecks S R pivot keep slot) := by unfold FaceChecks; infer_instance

def AllLifts := ∀ a, NonnegativeLifts (S.face a).data (slot a) (R.face a).data.loser

/-- Both original-speed LV flows have the ordered attracting boundary cycle
and an open positive basin. Reduced persistence comes from the source weights. -/
theorem preserves_cycle (GS : Geometry N K) (GR : Geometry M K)
    (matched : Catalogue.SchurMatch S R pivot keep)
    (sourceFit : S.Fits) (valid : ∀ a, (S.face a).Valid)
    (gs : GS.Valid S) (ss : ∀ i, (GS.ambient S).capRate i < 0) (sepS : Geometry.Separated S)
    (reducedFit : R.Fits) (gr : GR.Valid R) (sr : ∀ i, (GR.ambient R).capRate i < 0)
    (sepR : Geometry.Separated R) (checks : FaceChecks S R pivot keep slot)
    (lifts : AllLifts S R slot) :
    Catalogue.SchurMatch S R pivot keep ∧ GS.Conclusion S ∧ GR.Conclusion R := by
  refine ⟨matched, Geometry.conclude sourceFit valid gs ss sepS,
    Geometry.conclude_of_conditions reducedFit (fun a => ?_) gr sr sepR⟩
  obtain ⟨_, _, eqs, aux, branch, sink⟩ := checks a
  exact ⟨conditions_of_lifts _ _ _ (valid a).1 eqs aux (lifts a), branch, sink⟩

end Maths.LotkaVolterraRelayReduction.NonnegativeLift
