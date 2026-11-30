import Maths.SixSpeciesClassification.FiveSupportTransport

/-! Positive mixtures of the five physical equilibria in H03 and H11.
Weights here have been divided by the corresponding positive determinant.
The row-2 loss on face 49 can have either sign. -/
namespace Maths.SixSpeciesClassification.FiveSupportTransport
noncomputable section

/-- The four strict guards and saturation force the signs used in weight
elimination. The physical contribution s J on 50 may first be dropped. -/
theorem forced_signs {A T J H K r F U V x y v z t : ℝ}
    (hT : 0 < T) (hJ : 0 < J) (hH : 0 < H) (hr : 0 < r) (hV : 0 < V)
    (hx : 0 < x) (hy : 0 < y) (hv : 0 < v) (hz : 0 < z) (ht : 0 < t)
    (row0 : J*t ≤ A*T*(x+y)) (row3 : H*z+K*t ≤ 0)
    (row4 : T*r*x+F*v ≤ 0) (row5 : U*x+V*y ≤ 0) :
    0 < A ∧ K < 0 ∧ F < 0 ∧ U < 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! h
    linarith only [row0,mul_pos hJ ht,
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h hT.le) (add_pos hx hy).le]
  · by_contra! h
    linarith only [row3,mul_pos hH hz,mul_nonneg h ht.le]
  · by_contra! h
    linarith only [row4,mul_pos (mul_pos hT hr) hx,mul_nonneg h hv.le]
  · by_contra! h
    linarith only [row5,mul_pos hV hy,mul_nonneg h hx.le]

/-- Sign-safe elimination with an upper bound on the row-2 loss numerator
at 49. Taking this bound to be zero handles a nonpositive loss. -/
theorem necessary_gap {A T J G H K r F U V L C Z x y v z t : ℝ}
    (hT : 0 < T) (hJ : 0 < J) (hG : 0 < G) (hH : 0 < H) (hr : 0 < r) (hV : 0 < V)
    (hA : 0 ≤ A) (hK : K ≤ 0) (hF : F ≤ 0) (hC : 0 ≤ C) (hZ : 0 ≤ Z)
    (hx : 0 < x) (link : V-U = L*r)
    (row0 : J*t ≤ A*T*(x+y)) (row2 : G*v ≤ C*z+Z*t)
    (row3 : H*z+K*t ≤ 0) (row4 : T*r*x+F*v ≤ 0) (row5 : U*x+V*y ≤ 0) :
    G*H*J*V + A*L*F*(Z*H-C*K) ≤ 0 := by
  let B := Z*H-C*K
  have hB : 0 ≤ B := sub_nonneg.mpr
    ((mul_nonpos_of_nonneg_of_nonpos hC hK).trans (mul_nonneg hZ hH.le))
  have bound : H*G*v ≤ B*t := by
    dsimp [B]
    linarith only [mul_le_mul_of_nonneg_left row2 hH.le,
      mul_nonpos_of_nonneg_of_nonpos hC row3]
  have jbound : J*H*G*v ≤ B*A*T*(x+y) := by
    linarith only [mul_le_mul_of_nonneg_left bound hJ.le, mul_le_mul_of_nonneg_left row0 hB]
  have consume : J*H*G*(T*r*x) ≤ (-F)*B*A*T*(x+y) := by
    linarith only [mul_le_mul_of_nonneg_left jbound (neg_nonneg.mpr hF),
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hJ.le hH.le) hG.le) row4]
  have mass : V*(x+y) ≤ (L*r)*x := by
    rw [← link]
    linarith only [row5]
  have final : (T*r*x)*(G*H*J*V + A*L*F*B) ≤ 0 := by
    have hn := mul_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.mpr hF) hB) hA) hT.le
    linarith only [mul_le_mul_of_nonneg_left consume hV.le,
      mul_le_mul_of_nonneg_left mass hn]
  by_contra! h
  exact (mul_pos (mul_pos (mul_pos hT hr) hx) h).not_ge final

end
end Maths.SixSpeciesClassification.FiveSupportTransport
