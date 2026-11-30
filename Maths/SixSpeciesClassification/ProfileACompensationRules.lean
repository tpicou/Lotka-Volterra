import Maths.SixSpeciesClassification.ProfileARowCertificates
import Maths.SixSpeciesClassification.ProfileAInvaders
import Maths.SixSpeciesClassification.ProfileAFaceExtension

/-! Actual-coefficient semantics for finite principal-basis and growth-order
deductions. Finite checks only select sufficient sign patterns; every selected
conclusion follows from a checked row identity over the original coefficients. -/
namespace Maths.SixSpeciesClassification.ProfileACompensationRules
open ProfileARealization ProfileAFormalFaces ProfileARowCertificates
  GrowthRowCertificate PositiveEquilibriumNormalization
noncomputable section

abbrev Rate (B : Interaction) (r : State) (s : Nat) (i : Fin 6) : ℝ :=
  formalRate B r (maskFace s) i
def Physical (B : Interaction) (r : State) (s : Nat) : Prop :=
  ∀ i ∈ maskFace s, 0 < formalFace B r (maskFace s) i

theorem physical_forward (B : Interaction) (r : State) (hB : RealizesCanonical B)
    (s t : Nat) (i : Fin 6) (hi : i ∈ maskFace s)
    (he : maskFace t = (maskFace s).erase i) (hs : Physical B r s) :
    0 < Rate B r t i := by
  change 0 < formalRate B r (maskFace t) i
  rw [he]
  exact (ProfileAFaceExtension.formalFace_pos_iff_rate_pos B r hB _ i hi).mp (hs i hi)

theorem physical_reverse (B : Interaction) (r : State) (hB : RealizesCanonical B)
    (s : Nat) (h : ∀ i ∈ maskFace s, 0 < formalRate B r ((maskFace s).erase i) i) :
    Physical B r s := by
  intro i hi
  exact (ProfileAFaceExtension.formalFace_pos_iff_rate_pos B r hB _ i hi).mpr (h i hi)

theorem physical_full (B : Interaction) (r q : State) (hB : RealizesCanonical B)
    (hq : ∀ i, 0 < q i) (heq : ∀ i, growth B r q i = 0) : Physical B r 63 := by
  have hm : maskFace 63 = Finset.univ := by decide
  have he : q = formalFace B r (maskFace 63) :=
    formalFace_unique B r hB _ q (by simp [hm]) (fun i _ => heq i)
  intro i _
  rw [← he]
  exact hq i

theorem physical_invader (B : Interaction) (r q : State) (hB : RealizesCanonical B)
    (hq : ∀ i, 0 < q i) (heq : ∀ i, growth B r q i = 0)
    (s : Nat) (hs : Physical B r s) (proper : ∃ i : Fin 6, i ∉ maskFace s) :
    ∃ i, i ∉ maskFace s ∧ 0 < Rate B r s i := by
  obtain ⟨i,hi,hg⟩ := ProfileAInvaders.physical_face_invader B r q
    (formalFace B r (maskFace s)) hB hq heq s
    ⟨(fun i hi => formalFace_absent B r _ i (by simpa [maskFace] using hi)),
     (fun i hi => hs i (by simpa [maskFace] using hi)),
     (fun i hi => formalFace_resident B r hB _ i (by simpa [maskFace] using hi))⟩
    (by simpa [maskFace] using proper)
  exact ⟨i,by simpa [maskFace] using hi,hg⟩

inductive InputKind | free | positive | nonpositive | resident
  deriving DecidableEq
inductive TermKind | zero | positive | negative | nonnegative | nonpositive | unknown
  deriving DecidableEq

def termKind (a b : CoefficientSign) : InputKind → TermKind
  | .resident => match b with
    | .zero => .zero | .positive => .negative | .negative => .positive | .unknown => .unknown
  | .positive => match a with
    | .zero => .zero | .positive => .positive | .negative => .negative | .unknown => .unknown
  | .nonpositive => match a with
    | .zero => .zero | .positive => .nonpositive | .negative => .nonnegative | .unknown => .unknown
  | .free => match a with | .zero => .zero | _ => .unknown

def TermKind.Holds : TermKind → ℝ → Prop
  | .zero, z => z = 0 | .positive, z => 0 < z | .negative, z => z < 0
  | .nonnegative, z => 0 ≤ z | .nonpositive, z => z ≤ 0 | .unknown, _ => True
def InputKind.Holds : InputKind → ℝ → ℝ → Prop
  | .resident, g, x => g = 0 ∧ 0 < x
  | .positive, g, x => x = 0 ∧ 0 < g
  | .nonpositive, g, x => x = 0 ∧ g ≤ 0
  | .free, _, x => x = 0

theorem termKind_sound (a b : CoefficientSign) (k : InputKind) (u v g x : ℝ)
    (ha : HasSign a u) (hb : HasSign b v) (hk : k.Holds g x) :
    (termKind a b k).Holds (u*g-v*x) := by
  cases k <;> cases a <;> cases b <;>
    simp_all [termKind,TermKind.Holds,InputKind.Holds,HasSign] <;> nlinarith

def TermKind.nonneg : TermKind → Bool
  | .zero | .positive | .nonnegative => true | _ => false
def TermKind.nonpos : TermKind → Bool
  | .zero | .negative | .nonpositive => true | _ => false

theorem TermKind.le_of_nonneg (k : TermKind) (z : ℝ)
    (h : k.Holds z) (hk : k.nonneg = true) : 0 ≤ z := by
  cases k <;> simp_all [TermKind.Holds,TermKind.nonneg] <;> linarith
theorem TermKind.le_of_nonpos (k : TermKind) (z : ℝ)
    (h : k.Holds z) (hk : k.nonpos = true) : z ≤ 0 := by
  cases k <;> simp_all [TermKind.Holds,TermKind.nonpos] <;> linarith

def inputKind (s p m : Nat) (j : Fin 6) : InputKind :=
  if ProfileACanonical.present s j then .resident
  else if ProfileACanonical.present p j then .positive
  else if ProfileACanonical.present m j then .nonpositive else .free

theorem inputKind_sound (B : Interaction) (r : State) (hB : RealizesCanonical B)
    (s p m : Nat) (hS : Physical B r s)
    (hp : ∀ j, ProfileACanonical.present p j → 0 < Rate B r s j)
    (hm : ∀ j, ProfileACanonical.present m j → Rate B r s j ≤ 0) (j : Fin 6) :
    (inputKind s p m j).Holds (Rate B r s j) (formalFace B r (maskFace s) j) := by
  unfold inputKind
  split_ifs with hs hpj hmj
  · exact ⟨formalRate_resident B r hB _ j (by simpa [maskFace] using hs),
      hS j (by simpa [maskFace] using hs)⟩
  · exact ⟨formalFace_absent B r _ j (by simpa [maskFace] using hs),hp j hpj⟩
  · exact ⟨formalFace_absent B r _ j (by simpa [maskFace] using hs),hm j hmj⟩
  · exact formalFace_absent B r _ j (by simpa [maskFace] using hs)

def basisKind (row : Fin 192) (s p m : Nat) (j : Fin 6) : TermKind :=
  termKind (rateSigns row j) (numeratorSigns row j) (inputKind s p m j)

theorem basis_positive (B : Interaction) (r : State) (hB : RealizesCanonical B)
    (row : Fin 192) (s p m : Nat)
    (weak : ∀ j, (basisKind row s p m j).nonneg = true)
    (strict : ∃ j, basisKind row s p m j = .positive)
    (hS : Physical B r s)
    (hp : ∀ j, ProfileACanonical.present p j → 0 < Rate B r s j)
    (hm : ∀ j, ProfileACanonical.present m j → Rate B r s j ≤ 0) :
    0 < Rate B r (rowMask row) (rowSpecies row) := by
  obtain ⟨c,ha,hb⟩ := original_certificates B hB row
  have terms (j : Fin 6) := termKind_sound _ _ _ _ _ _ _ (ha j) (hb j)
    (inputKind_sound B r hB s p m hS hp hm j)
  have hsum : 0 < ∑ j, (c.rateCoefficient j * Rate B r s j -
      c.numerator j * formalFace B r (maskFace s) j) := by
    apply Finset.sum_pos' (fun j _ => TermKind.le_of_nonneg _ _ (terms j) (weak j))
    obtain ⟨j,hj⟩ := strict
    refine ⟨j,Finset.mem_univ _,?_⟩
    have ht := terms j
    change (basisKind row s p m j).Holds _ at ht
    rw [hj] at ht
    exact ht
  have he := c.formal_expansion r (formalFace B r (maskFace s)) hB
  change c.scale * Rate B r (rowMask row) (rowSpecies row) = _ at he
  change c.scale * Rate B r (rowMask row) (rowSpecies row) =
    ∑ j, (c.rateCoefficient j * Rate B r s j - c.numerator j * formalFace B r (maskFace s) j) at he
  rw [← he] at hsum
  exact (mul_pos_iff_of_pos_left c.scale_positive).mp hsum

theorem basis_nonpositive (B : Interaction) (r : State) (hB : RealizesCanonical B)
    (row : Fin 192) (s p m : Nat)
    (weak : ∀ j, (basisKind row s p m j).nonpos = true)
    (hS : Physical B r s)
    (hp : ∀ j, ProfileACanonical.present p j → 0 < Rate B r s j)
    (hm : ∀ j, ProfileACanonical.present m j → Rate B r s j ≤ 0) :
    Rate B r (rowMask row) (rowSpecies row) ≤ 0 := by
  obtain ⟨c,ha,hb⟩ := original_certificates B hB row
  have hsum : (∑ j, (c.rateCoefficient j * Rate B r s j -
      c.numerator j * formalFace B r (maskFace s) j)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro j _
    exact TermKind.le_of_nonpos _ _ (termKind_sound _ _ _ _ _ _ _ (ha j) (hb j)
      (inputKind_sound B r hB s p m hS hp hm j)) (weak j)
  have he := c.formal_expansion r (formalFace B r (maskFace s)) hB
  change c.scale * Rate B r (rowMask row) (rowSpecies row) =
    ∑ j, (c.rateCoefficient j * Rate B r s j - c.numerator j * formalFace B r (maskFace s) j) at he
  rw [← he] at hsum
  have hscale := c.scale_positive
  nlinarith

def pairKind (a : CoefficientSign) (s t : Nat) (j : Fin 6) : TermKind :=
  if ProfileACanonical.present s j then
    if ProfileACanonical.present t j then .zero else
      match a with
      | .zero => .zero | .positive => .negative | .negative => .positive | .unknown => .unknown
  else if ProfileACanonical.present t j then
    match a with
    | .zero => .zero | .positive => .positive | .negative => .negative | .unknown => .unknown
  else .zero

theorem pairKind_sound (B : Interaction) (r : State) (row : Fin 192) (s t : Nat)
    (c : Certificate B (maskFace (rowMask row)) (rowSpecies row))
    (hrow : maskFace (rowMask row) = maskFace s ∩ maskFace t)
    (hb : ∀ j, HasSign (numeratorSigns row j) (c.numerator j))
    (hs : Physical B r s) (ht : Physical B r t) (j : Fin 6) :
    (pairKind (numeratorSigns row j) s t j).Holds
      (c.numerator j * (formalFace B r (maskFace t) j-formalFace B r (maskFace s) j)) := by
  have hsign := hb j
  unfold pairKind
  split_ifs with hjS hjT hjT
  · have hz := c.numerator_resident j (by rw [hrow]; simp [maskFace,hjS,hjT])
    simp [TermKind.Holds,hz]
  · have hz := formalFace_absent B r (maskFace t) j (by simpa [maskFace] using hjT)
    have hp := hs j (by simpa [maskFace] using hjS)
    rw [hz]
    cases hsg : numeratorSigns row j <;>
      simp [hsg,HasSign,TermKind.Holds] at hsign ⊢
    all_goals first | exact mul_neg_of_neg_of_pos hsign hp | solve | simp_all | nlinarith
  · have hz := formalFace_absent B r (maskFace s) j (by simpa [maskFace] using hjS)
    have hp := ht j (by simpa [maskFace] using hjT)
    rw [hz]
    cases hsg : numeratorSigns row j <;>
      simp [hsg,HasSign,TermKind.Holds] at hsign ⊢
    all_goals first | exact mul_neg_of_neg_of_pos hsign hp | solve | simp_all | nlinarith
  · rw [formalFace_absent B r (maskFace s) j (by simpa [maskFace] using hjS),
      formalFace_absent B r (maskFace t) j (by simpa [maskFace] using hjT)]
    simp [TermKind.Holds]

theorem pair_difference (B : Interaction) (r : State) (hB : RealizesCanonical B)
    (row : Fin 192) (s t : Nat)
    (c : Certificate B (maskFace (rowMask row)) (rowSpecies row))
    (hrow : maskFace (rowMask row) = maskFace s ∩ maskFace t) :
    c.scale * (Rate B r t (rowSpecies row)-Rate B r s (rowSpecies row)) =
      ∑ j, c.numerator j * (formalFace B r (maskFace t) j-formalFace B r (maskFace s) j) := by
  apply c.common_resident_difference
  · intro j hj
    rw [hrow] at hj
    exact formalFace_resident B r hB _ j (Finset.mem_inter.mp hj).1
  · intro j hj
    rw [hrow] at hj
    exact formalFace_resident B r hB _ j (Finset.mem_inter.mp hj).2

theorem pair_mono (B : Interaction) (r : State) (hB : RealizesCanonical B)
    (row : Fin 192) (s t : Nat)
    (hrow : maskFace (rowMask row) = maskFace s ∩ maskFace t)
    (weak : ∀ j, (pairKind (numeratorSigns row j) s t j).nonneg = true)
    (hs : Physical B r s) (ht : Physical B r t) :
    Rate B r s (rowSpecies row) ≤ Rate B r t (rowSpecies row) := by
  obtain ⟨c,_,hb⟩ := original_certificates B hB row
  have hsum := Finset.sum_nonneg (s := Finset.univ) (fun j _ =>
    TermKind.le_of_nonneg _ _ (pairKind_sound B r row s t c hrow hb hs ht j) (weak j))
  rw [← pair_difference B r hB row s t c hrow] at hsum
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left c.scale_positive).mp hsum)

theorem pair_strictMono (B : Interaction) (r : State) (hB : RealizesCanonical B)
    (row : Fin 192) (s t : Nat)
    (hrow : maskFace (rowMask row) = maskFace s ∩ maskFace t)
    (weak : ∀ j, (pairKind (numeratorSigns row j) s t j).nonneg = true)
    (strict : ∃ j, pairKind (numeratorSigns row j) s t j = .positive)
    (hs : Physical B r s) (ht : Physical B r t) :
    Rate B r s (rowSpecies row) < Rate B r t (rowSpecies row) := by
  obtain ⟨c,_,hb⟩ := original_certificates B hB row
  have hsum : 0 < ∑ j, c.numerator j *
      (formalFace B r (maskFace t) j-formalFace B r (maskFace s) j) := by
    apply Finset.sum_pos' (fun j _ =>
      TermKind.le_of_nonneg _ _ (pairKind_sound B r row s t c hrow hb hs ht j) (weak j))
    obtain ⟨j,hj⟩ := strict
    refine ⟨j,Finset.mem_univ _,?_⟩
    have h := pairKind_sound B r row s t c hrow hb hs ht j
    rw [hj] at h
    exact h
  rw [← pair_difference B r hB row s t c hrow] at hsum
  exact sub_pos.mp ((mul_pos_iff_of_pos_left c.scale_positive).mp hsum)

end
end Maths.SixSpeciesClassification.ProfileACompensationRules
