import Maths.SixSpeciesClassification.CondensedRealMatch
import Maths.SixSpeciesClassification.CondensedMonomial
import Maths.SixSpeciesClassification.CondensedTemplate

/-! Connect explicit determinant expansions and occurrence matches to
the estimate needed by the template reduction. -/
namespace Maths.SixSpeciesClassification.CondensedReturns

theorem triangle_bound (a b : Nat)
    (b0 b1 b2 A0 A1 A2 : Poly)
    (c0 : ∀ x : Nat → ℝ, (∀ i, 0 ≤ x i) → (templateMatrix a b x).adjugate 0 1 ≤ ev x b0)
    (c1 : ∀ x : Nat → ℝ, (∀ i, 0 ≤ x i) → (templateMatrix a b x).adjugate 1 2 ≤ ev x b1)
    (c2 : ∀ x : Nat → ℝ, (∀ i, 0 ≤ x i) → (templateMatrix a b x).adjugate 2 0 ≤ ev x b2)
    (d0 : ∀ x, (templateMatrix a b x).adjugate 0 0 = ev x A0)
    (d1 : ∀ x, (templateMatrix a b x).adjugate 1 1 = ev x A1)
    (d2 : ∀ x, (templateMatrix a b x).adjugate 2 2 = ev x A2)
    (matchProof : ∀ x : Nat → ℝ, (∀ i, 0 ≤ x i) →
      value x [b0, b1, b2] ≤ value x [A0, A1, A2]) :
    (Template.mk 3 a b).Bound := by
  intro n _ size
  change 3 = n at size
  subst n
  intro row idRow _ A weak principal
  obtain ⟨x,hx,rfl⟩ := weak.as_template
  let major : Fin 3 → ℝ := ![ev x b0, ev x b1, ev x b2]
  have e0 : row 0 = 0 := Fin.ext (idRow 0)
  have e1 : row 1 = 1 := Fin.ext (idRow 1)
  have e2 : row 2 = 2 := Fin.ext (idRow 2)
  have hit : ∀ t, (templateMatrix a b x).adjugate (row t) (row (finRotate 3 t)) ≤ major t := by
    intro t
    fin_cases t
    · change (templateMatrix a b x).adjugate (row 0) (row 1) ≤ ev x b0
      rw [e0,e1]
      exact c0 x hx
    · change (templateMatrix a b x).adjugate (row 1) (row 2) ≤ ev x b1
      rw [e1,e2]
      exact c1 x hx
    · change (templateMatrix a b x).adjugate (row 2) (row 0) ≤ ev x b2
      rw [e2,e0]
      exact c2 x hx
  have lhs : (∏ t, major t) = value x [b0, b1, b2] := by
    simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,value,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one]
    rfl
  have rhs : (∏ t, (templateMatrix a b x).adjugate (row t) (row t)) = value x [A0, A1, A2] := by
    simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
    change (templateMatrix a b x).adjugate (row 0) (row 0) * ((templateMatrix a b x).adjugate (row 1) (row 1) * ((templateMatrix a b x).adjugate (row 2) (row 2))) = _
    rw [e0,e1,e2,d0,d1,d2]
    simp only [value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  apply triangle_estimate _ principal row major hit
  rw [lhs,rhs]
  exact matchProof x hx

theorem quadrangle_bound (a b : Nat)
    (b0 b1 b2 b3 A0 A1 A2 A3 D M0 M1 M2 M3 : Poly)
    (c0 : ∀ x : Nat → ℝ, (∀ i, 0 ≤ x i) → (templateMatrix a b x).adjugate 0 1 ≤ ev x b0)
    (c1 : ∀ x : Nat → ℝ, (∀ i, 0 ≤ x i) → (templateMatrix a b x).adjugate 1 2 ≤ ev x b1)
    (c2 : ∀ x : Nat → ℝ, (∀ i, 0 ≤ x i) → (templateMatrix a b x).adjugate 2 3 ≤ ev x b2)
    (c3 : ∀ x : Nat → ℝ, (∀ i, 0 ≤ x i) → (templateMatrix a b x).adjugate 3 0 ≤ ev x b3)
    (d0 : ∀ x, (templateMatrix a b x).adjugate 0 0 = ev x A0)
    (d1 : ∀ x, (templateMatrix a b x).adjugate 1 1 = ev x A1)
    (d2 : ∀ x, (templateMatrix a b x).adjugate 2 2 = ev x A2)
    (d3 : ∀ x, (templateMatrix a b x).adjugate 3 3 = ev x A3)
    (det : ∀ x, (templateMatrix a b x).det = ev x D)
    (m0 : ∀ x, deletePair (templateMatrix a b x) 0 1 = ev x M0)
    (m1 : ∀ x, deletePair (templateMatrix a b x) 1 2 = ev x M1)
    (m2 : ∀ x, deletePair (templateMatrix a b x) 2 3 = ev x M2)
    (m3 : ∀ x, deletePair (templateMatrix a b x) 3 0 = ev x M3)
    (matchProof : ∀ x : Nat → ℝ, (∀ i, 0 ≤ x i) →
      value x [b0, b1, b2, b3] ≤ value x [A0, A1, A2, A3] + value x [D,D,M0,M2] ∧
      value x [b0, b1, b2, b3] ≤ value x [A0, A1, A2, A3] + value x [D,D,M1,M3]) :
    (Template.mk 4 a b).Bound := by
  intro n _ size
  change 4 = n at size
  subst n
  intro row idRow _ A weak principal
  obtain ⟨x,hx,rfl⟩ := weak.as_template
  let major : Fin 4 → ℝ := ![ev x b0, ev x b1, ev x b2, ev x b3]
  have e0 : row 0 = 0 := Fin.ext (idRow 0)
  have e1 : row 1 = 1 := Fin.ext (idRow 1)
  have e2 : row 2 = 2 := Fin.ext (idRow 2)
  have e3 : row 3 = 3 := Fin.ext (idRow 3)
  have hit : ∀ t, (templateMatrix a b x).adjugate (row t) (row (finRotate 4 t)) ≤ major t := by
    intro t
    fin_cases t
    · change (templateMatrix a b x).adjugate (row 0) (row 1) ≤ ev x b0
      rw [e0,e1]
      exact c0 x hx
    · change (templateMatrix a b x).adjugate (row 1) (row 2) ≤ ev x b1
      rw [e1,e2]
      exact c1 x hx
    · change (templateMatrix a b x).adjugate (row 2) (row 3) ≤ ev x b2
      rw [e2,e3]
      exact c2 x hx
    · change (templateMatrix a b x).adjugate (row 3) (row 0) ≤ ev x b3
      rw [e3,e0]
      exact c3 x hx
  have lhs : (∏ t, major t) = value x [b0, b1, b2, b3] := by
    simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,value,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one]
    rfl
  have rhs : (∏ t, (templateMatrix a b x).adjugate (row t) (row t)) = value x [A0, A1, A2, A3] := by
    simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
    change (templateMatrix a b x).adjugate (row 0) (row 0) * ((templateMatrix a b x).adjugate (row 1) (row 1) * ((templateMatrix a b x).adjugate (row 2) (row 2) * ((templateMatrix a b x).adjugate (row 3) (row 3)))) = _
    rw [e0,e1,e2,e3,d0,d1,d2,d3]
    simp only [value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  apply quadrangle_estimate _ principal row major hit
  · rw [lhs,rhs,det,e0,e1,e2,e3,m0,m2]
    simpa only [value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      pow_two,mul_assoc] using (matchProof x hx).1
  · rw [lhs,rhs,det,e0,e1,e2,e3,m1,m3]
    simpa only [value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      pow_two,mul_assoc] using (matchProof x hx).2

end Maths.SixSpeciesClassification.CondensedReturns
