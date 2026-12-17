import Maths.SixSpeciesClassification.Hybrid.MinorIncidence
import Maths.SixSpeciesClassification.Hybrid.MinorProducts414

/-! A common assignment of the 768 face atom slots. Clearing a resident
bit changes the basis column that the numerator immediately replaces.
The two resulting determinant values therefore agree exactly. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorIncidence
open Maths.Counterexample
open ProfileARowCertificates (maskFace)
open MinorSigns (strict value basisColumns)
noncomputable section

theorem erase_lt (s : Fin 64) (i : Species) : erase s i < 64 := by
  unfold erase
  split
  · exact lt_of_le_of_lt (Nat.sub_le _ _) s.isLt
  · exact s.isLt

set_option maxHeartbeats 3000000 in
theorem erase_mask : ∀ (s : Fin 64) (i : Species),
    maskFace (erase s i) = (maskFace s.val).erase i := by
  decide +kernel

theorem atom_bounds (s : Fin 64) (i : Species) (b : Bool) :
    1 ≤ atom s i b ∧ atom s i b ≤ 768 := by
  have h := erase_lt s i
  unfold atom
  split <;> omega

def speciesAt (n : Nat) : Species := ⟨(n - 1) % 6,Nat.mod_lt _ (by decide)⟩
def faceAt (n : Nat) : Nat := ((n - 1) % 384) / 6
def negativeAt (n : Nat) : Bool := decide (385 ≤ n)

theorem atom_decode (s : Fin 64) (i : Species) (b : Bool) :
    speciesAt (atom s i b) = i ∧ faceAt (atom s i b) = erase s i ∧
    negativeAt (atom s i b) = b := by
  have h := erase_lt s i
  refine ⟨Fin.ext ?_,?_,?_⟩
  · change (atom s i b - 1) % 6 = i.val
    unfold atom
    split <;> omega
  · unfold faceAt atom
    split <;> omega
  · cases b <;> simp [negativeAt,atom] <;> omega

def atomTruth (B : Interaction) (r : State) (n : Nat) : Prop :=
  strict (value B r (Function.update (basisColumns (maskFace (faceAt n))) (speciesAt n) 12))
    (negativeAt n)

theorem atomTruth_atoms (B : Interaction) (r : State) : Atoms (atomTruth B r) B r := by
  intro s i b
  obtain ⟨x,y,z⟩ := atom_decode s i b
  rw [atomTruth,x,y,z,erase_mask,← MinorSigns.numerator_erase]

theorem atoms_of_lower {v : Nat → Prop} {B : Interaction} {r : State}
    (same : ∀ n, 1 ≤ n → n ≤ 768 → (v n ↔ atomTruth B r n)) : Atoms v B r := by
  intro s i b
  obtain ⟨lo,hi⟩ := atom_bounds s i b
  exact (same _ lo hi).trans (atomTruth_atoms B r s i b)

theorem atoms414 {base : Nat → Prop} {B : Interaction} {r : State} (h : Atoms base B r) :
    Atoms (MinorProducts414.truth base B r) B r := by
  intro s i b
  have hi := (atom_bounds s i b).2
  exact (MinorProducts414.lower base B r (atom s i b) (by omega)).trans (h s i b)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``erase_mask, ``atom_bounds, ``atom_decode, ``atomTruth_atoms, ``atoms_of_lower, ``atoms414] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.MinorIncidence
