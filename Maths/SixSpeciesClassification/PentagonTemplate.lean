import Maths.SixSpeciesClassification.PentagonEstimate
import Maths.SixSpeciesClassification.PentagonMatch
import Maths.SixSpeciesClassification.CondensedTemplate

/-! A closed inverse estimate on the five ordered vertices of the
mixture template. The sign conditions permit any subset of its entries
to vanish, subject to principal positivity of the actual matrix. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.PentagonTemplate

/-- Here A is the negative of the interaction matrix. The ordered
vertices are 0, 1, 2, 3, 4. The inverse and the minors use all six indices. -/
theorem estimate (A : Matrix (Fin 6) (Fin 6) ℝ)
    (weak : WeakSigns 0x36a823478 0x240021440 A)
    (principal : PrincipalGrowth.PrincipalPositive 6 A)
    (row : Fin 5 ↪ Fin 6) (idRow : ∀ i, (row i).val = i.val) :
    RingEstimate row (finRotate 5) (fun i j => A⁻¹ i j) := by
  obtain ⟨x,hx,rfl⟩ := weak.as_template
  let major : Fin 5 → ℝ := ![ev x b0, ev x b1, ev x b2, ev x b3, ev x b4]
  have e0 : row 0 = 0 := Fin.ext (idRow 0)
  have e1 : row 1 = 1 := Fin.ext (idRow 1)
  have e2 : row 2 = 2 := Fin.ext (idRow 2)
  have e3 : row 3 = 3 := Fin.ext (idRow 3)
  have e4 : row 4 = 4 := Fin.ext (idRow 4)
  let T := templateMatrix 0x36a823478 0x240021440 x
  have hit : ∀ i, T.adjugate (row i) (row (finRotate 5 i)) ≤ major i := by
    intro i
    fin_cases i
    · change T.adjugate (row 0) (row 1) ≤ ev x b0
      rw [e0,e1]
      exact cross0 x hx
    · change T.adjugate (row 1) (row 2) ≤ ev x b1
      rw [e1,e2]
      exact cross1 x hx
    · change T.adjugate (row 2) (row 3) ≤ ev x b2
      rw [e2,e3]
      exact cross2 x hx
    · change T.adjugate (row 3) (row 4) ≤ ev x b3
      rw [e3,e4]
      exact cross3 x hx
    · change T.adjugate (row 4) (row 0) ≤ ev x b4
      rw [e4,e0]
      exact cross4 x hx
  have lhs : (∏ i, major i) = value x src := by
    simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,src,value,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one]
    rfl
  have rhs : (∏ i, T.adjugate (row i) (row i)) = value x U := by
    simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
    change T.adjugate (row 0) (row 0) * (T.adjugate (row 1) (row 1) *
      (T.adjugate (row 2) (row 2) * (T.adjugate (row 3) (row 3) *
       T.adjugate (row 4) (row 4)))) = _
    unfold T
    rw [e0,e1,e2,e3,e4,diag0,diag1,diag2,diag3,diag4]
    simp only [U,value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  apply pentagon_estimate T principal row major hit
  · rw [lhs,rhs,e0,e1,e2,e3,e4]
    unfold T
    rw [det_eq,diag0,pair1,pair3]
    simpa only [L,value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      pow_two,mul_assoc] using (match_bound x hx).1
  · rw [lhs,rhs,e0,e1,e2,e3,e4]
    unfold T
    rw [det_eq,diag1,pair2,pair4]
    simpa only [R,value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      pow_two,mul_assoc] using (match_bound x hx).2

/-- The template bound in the same form as the smaller ring certificates. -/
theorem bound : (Template.mk 5 0x36a823478 0x240021440).Bound := by
  intro n _ size
  change 5 = n at size
  subst n
  intro row idRow _ A weak principal
  exact estimate A weak principal row idRow

end Maths.SixSpeciesClassification.CondensedReturns.PentagonTemplate
