import Maths.SixSpeciesClassification.MultiGainApplication

/-! One gain graph for four source species. Each vertex may gain at the
next two vertices in cyclic order. The only longer simple cycles are
the four consecutive triangles and the full quadrangle. Two-cycles use
principal positivity directly, without any polynomial comparison. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.FourGain
open MultiGainWeights (gain edge)
noncomputable section

abbrev E (t u : Fin 4) : Prop := u = t + 1 ∨ u = t + 2

def crossing (C : Fin 6 → Fin 6 → ℝ) (i j : Fin 6) : ℝ := max (C i j) 0 / C i i

def triangle (C : Fin 6 → Fin 6 → ℝ) (i j k : Fin 6) : Prop :=
  crossing C i j * crossing C j k * crossing C k i ≤ 1

def quadrangle (C : Fin 6 → Fin 6 → ℝ) (i j k l : Fin 6) : Prop :=
  crossing C i j * crossing C j k * crossing C k l * crossing C l i ≤ 1

structure Bounds (row : Fin 4 → Fin 6) (C : Fin 6 → Fin 6 → ℝ) : Prop where
  tri : ∀ t, triangle C (row t) (row (t+1)) (row (t+2))
  quad : quadrangle C (row 0) (row 1) (row 2) (row 3)

variable {C : Fin 6 → Fin 6 → ℝ} {row : Fin 4 → Fin 6}

theorem triangle.rotate {i j k : Fin 6} (h : triangle C i j k) : triangle C j k i := by
  unfold triangle at h ⊢
  rwa [mul_comm _ (crossing C i j), ← mul_assoc]

theorem quadrangle.rotate {i j k l : Fin 6} (h : quadrangle C i j k l) :
    quadrangle C j k l i := by
  unfold quadrangle at h ⊢
  rwa [mul_comm _ (crossing C i j), ← mul_assoc, ← mul_assoc]

/-- The two-cycle inequality holds for any two distinct species. -/
theorem pair_bound (A : PrincipalGrowth.Square 6)
    (principal : PrincipalGrowth.PrincipalPositive 6 A) {i j : Fin 6} (hne : i ≠ j) :
    crossing (fun x y => A⁻¹ x y) i j * crossing (fun x y => A⁻¹ x y) j i ≤ 1 := by
  have pos : 0 < A.det := principal.1
  have unit : IsUnit A.det := isUnit_iff_ne_zero.mpr pos.ne'
  have diag (k : Fin 6) : 0 < A⁻¹ k k := by
    have hd : 0 < A.adjugate k k := by
      rw [PrincipalExtension.adjugate_diag_subtype]
      exact PrincipalRestriction.det_submatrix_pos A principal _ Subtype.val_injective
    rw [adjugate_entry A unit] at hd
    exact pos_of_mul_pos_right hd pos.le
  change max (A⁻¹ i j) 0 / A⁻¹ i i * (max (A⁻¹ j i) 0 / A⁻¹ j j) ≤ 1
  rcases le_total (A⁻¹ i j) 0 with h | h
  · rw [max_eq_right h, zero_div, zero_mul]
    exact zero_le_one
  rcases le_total (A⁻¹ j i) 0 with z | z
  · rw [max_eq_right z, zero_div, mul_zero]
    exact zero_le_one
  rw [max_eq_left h, max_eq_left z, div_mul_div_comm,
    div_le_iff₀ (mul_pos (diag i) (diag j)), one_mul]
  apply le_of_lt
  apply sub_pos.mp
  apply pos_of_mul_pos_left _ pos.le
  rw [inverse_pair_det A unit hne]
  exact PrincipalRestriction.det_submatrix_pos A principal
    (fun k : {k // ¬ (k = i ∨ k = j)} => k.val) Subtype.val_injective

private theorem no_loop : ∀ i, ¬ E i i := by decide +kernel

-- Lists in `gain` are in predecessor order.
private theorem three : ∀ i j k : Fin 4, [i,j,k].Nodup → E j i → E k j → E i k →
    (k = i+1 ∧ j = i+2) ∨ (j = k+1 ∧ i = k+2) ∨ (i = j+1 ∧ k = j+2) := by
  decide +kernel

private theorem four : ∀ i j k l : Fin 4, [i,j,k,l].Nodup → E j i → E k j → E l k → E i l →
    (i = 0 ∧ j = 3 ∧ k = 2 ∧ l = 1) ∨ (i = 1 ∧ j = 0 ∧ k = 3 ∧ l = 2) ∨
    (i = 2 ∧ j = 1 ∧ k = 0 ∧ l = 3) ∨ (i = 3 ∧ j = 2 ∧ k = 1 ∧ l = 0) := by
  decide +kernel

private theorem Bounds.three_cycle (h : Bounds row C) (i j k : Fin 4)
    (nd : [i,j,k].Nodup) (a : E j i) (b : E k j) (c : E i k) :
    triangle C (row i) (row k) (row j) := by
  rcases three i j k nd a b c with ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩
  · rw [p,q]
    exact h.tri i
  · rw [p,q]
    exact (h.tri k).rotate.rotate
  · rw [p,q]
    exact (h.tri j).rotate

private theorem Bounds.four_cycle (h : Bounds row C) (i j k l : Fin 4)
    (nd : [i,j,k,l].Nodup) (a : E j i) (b : E k j) (c : E l k) (d : E i l) :
    quadrangle C (row i) (row l) (row k) (row j) := by
  rcases four i j k l nd a b c d with
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact h.quad
  · exact h.quad.rotate
  · exact h.quad.rotate.rotate
  · exact h.quad.rotate.rotate.rotate

/-- Five explicit inequalities suffice for every simple cycle of the graph. -/
theorem Bounds.cycles {A : PrincipalGrowth.Square 6} (h : Bounds row (fun i j => A⁻¹ i j))
    (inj : Function.Injective row) (principal : PrincipalGrowth.PrincipalPositive 6 A)
    (i : Fin 4) (xs : List (Fin 4)) (nd : (i :: xs).Nodup) :
    gain (edge E (fun t u => A⁻¹ (row t) (row u))) i (xs ++ [i]) ≤ 1 := by
  cases xs with
  | nil => simp [gain, edge, no_loop]
  | cons j xs =>
    by_cases a : E j i
    · cases xs with
      | nil =>
        by_cases b : E i j
        · simp only [List.cons_append, List.nil_append, gain, one_mul, edge, a, b, ite_true]
          exact pair_bound A principal (inj.ne (show i ≠ j by simpa using nd))
        · simp [gain, edge, b]
      | cons k xs =>
        by_cases b : E k j
        · cases xs with
          | nil =>
            by_cases c : E i k
            · simp only [List.cons_append, List.nil_append, gain, one_mul, edge, a, b, c, ite_true]
              exact h.three_cycle i j k nd a b c
            · simp [gain, edge, c]
          | cons l xs =>
            cases xs with
            | nil =>
              by_cases c : E l k
              · by_cases d : E i l
                · simp only [List.cons_append, List.nil_append, gain, one_mul, edge, a, b, c, d, ite_true]
                  exact h.four_cycle i j k l nd a b c d
                · simp [gain, edge, d]
              · simp [gain, edge, c]
            | cons m xs =>
              have size := nd.length_le_card
              simp only [List.length_cons, Fintype.card_fin] at size
              omega
        · simp [gain, edge, b]
    · simp [gain, edge, a]

end
end Maths.SixSpeciesClassification.CondensedReturns.FourGain
