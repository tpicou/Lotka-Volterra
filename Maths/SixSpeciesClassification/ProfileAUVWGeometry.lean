import Maths.SixSpeciesClassification.ProfileAUVWLocalization

/-! Displayed complementary coordinates and their signs for the nine finite
queries. The intrinsic vector comes from the original positive equilibrium. -/
namespace Maths.SixSpeciesClassification.ProfileAUVWGeometry
open ProfileAUVWExclusion ProfileAUVWRealization ProfileAUVWMixtures ProfileAFormalFaces
open ProfileAUVWBasis ProfileAUVWBoundary ProfileAUVWSignedBasis ProfileAUVWSignEquation
open ProfileARowCertificates (maskFace)
noncomputable section

def erase (s : Mask) (i : Fin 6) : Mask := Fin.ofNat 64 (s.val - if resident s i then 2^i.val else 0)

theorem erase_resident : ∀ (s : Mask) (i j : Fin 6),
    resident (erase s i) j = (if j = i then false else resident s j) := by decide

def coordAt (p : Parameters) (s : Mask) (i : Fin 6) :=
  coord (-matrix p) (intrinsic p) (resident s) i

def physical (p : Parameters) (s : Mask) : Prop :=
  ∀ i : Fin 6, resident s i = true → 0 < coordAt p s i

def rate (p : Parameters) (s : Mask) (i : Fin 6) : ℝ :=
  if resident s i then 0 else coordAt p s i

theorem present_iff (s : Mask) (i : Fin 6) : i ∈ maskFace s.val ↔ resident s i = true := by
  simp [maskFace,ProfileACanonical.present,resident]

theorem keep_eq (s : Mask) : (fun j => decide (j ∈ maskFace s.val)) = resident s := by
  funext j
  simp [present_iff]

theorem sign_erase (p : Parameters) (hp : Positive p) (s : Mask) (i : Fin 6) :
    (0 < coordAt p (erase s i) i ↔ 0 < coordAt p s i) ∧
    (coordAt p (erase s i) i < 0 ↔ coordAt p s i < 0) := by
  have hA := ProfileAUVWPrincipal.displayed_principal p hp
  have eq : Function.update (resident s) i false = resident (erase s i) := by
    funext j
    by_cases h : j = i <;> simp [erase_resident,Function.update,h]
  have same := erase_numerator (-matrix p) hA (intrinsic p) (resident s) i
  rw [eq] at same
  have h := basis_det_pos _ hA (resident s)
  have e := basis_det_pos _ hA (resident (erase s i))
  constructor
  · unfold coordAt
    rw [← mul_pos_iff_of_pos_left e,← same,mul_pos_iff_of_pos_left h]
  · unfold coordAt
    have neg (a b : ℝ) (ha : 0 < a) : a * b < 0 ↔ b < 0 := by
      constructor
      · intro hab
        rcases mul_neg_iff.mp hab with h | h <;> linarith [h.1,h.2]
      · exact mul_neg_of_pos_of_neg ha
    rw [← neg _ _ e,← same,neg _ _ h]

theorem rate_eq (p : Parameters) (hp : Positive p) (s : Mask) (i : Fin 6) :
    formalRate (matrix p) (intrinsic p) (maskFace s.val) i = rate p s i := by
  rw [formalRate_eq_coord _ (ProfileAUVWPrincipal.displayed_principal p hp),keep_eq]
  simp [rate,coordAt,present_iff]

theorem population_eq (p : Parameters) (hp : Positive p) (s : Mask) (i : Fin 6) :
    formalFace (matrix p) (intrinsic p) (maskFace s.val) i =
      if resident s i then coordAt p s i else 0 := by
  rw [← populations_eq _ (ProfileAUVWPrincipal.displayed_principal p hp)]
  simp [population,present_iff,coordAt]

theorem full_physical (p : Parameters) (hp : Positive p) : physical p 63 := by
  have full : maskFace 63 = Finset.univ := by decide
  have eq : (fun _ => (1:ℝ)) = formalFace (matrix p) (intrinsic p) (maskFace 63) := by
    apply formalFace_unique_of_principal _ _ (ProfileAUVWPrincipal.displayed_principal p hp)
    · simp [full]
    · intro i _
      simp [PositiveEquilibriumNormalization.growth,intrinsic]
  intro i hi
  have coord := population_eq p hp 63 i
  change formalFace (matrix p) (intrinsic p) (maskFace 63) i = _ at coord
  rw [← eq] at coord
  simp only [hi,ite_true] at coord
  rw [← coord]
  exact zero_lt_one

theorem nested_gain (p : Parameters) (hp : Positive p) (s t : Mask)
    (sub : maskFace s.val ⊂ maskFace t.val) (outer : physical p t) :
    ∃ i, resident t i = true ∧ resident s i = false ∧ 0 < coordAt p s i := by
  obtain ⟨i,it,is,gain⟩ := invader_of_subset _ (ProfileAUVWPrincipal.displayed_principal p hp)
    (intrinsic p) _ _ sub (by
      intro j hj
      have h := (present_iff t j).mp hj
      simpa [population_eq p hp t j,h] using outer j h)
  have ht := (present_iff t i).mp it
  have hs : resident s i = false := Bool.eq_false_iff.mpr (fun h => is ((present_iff s i).mpr h))
  exact ⟨i,ht,hs,by simpa [rate_eq p hp s i,rate,hs] using gain⟩

theorem face13_gain (p : Parameters) (hp : Positive p) :
    0 < coordAt p 13 4 ∨ 0 < coordAt p 13 5 := by
  let x := formalFace (matrix p) (intrinsic p) (maskFace 13)
  have res (i : Fin 6) (hi : i ∈ maskFace 13) : growth p x i = 0 :=
    (growth_eq_perCapita p x i).trans (formalFace_resident_of_principal _ _
      (ProfileAUVWPrincipal.displayed_principal p hp) _ i hi)
  have g (i : Fin 6) (h : resident 13 i = false) : growth p x i = coordAt p 13 i := by
    rw [growth_eq_perCapita]
    exact (rate_eq p hp 13 i).trans (by simp [rate,h])
  have result := ProfileAUVWLocalization.invader_four_or_five hp x
    (formalFace_absent _ _ _ 4 (by decide)) (formalFace_absent _ _ _ 5 (by decide))
    (Or.inr (res 2 (by decide))) (Or.inr (res 3 (by decide)))
  simpa only [g 4 (by decide),g 5 (by decide)] using result

end
end Maths.SixSpeciesClassification.ProfileAUVWGeometry
