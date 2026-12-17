import Maths.SixSpeciesClassification.ProfileAFormalFaces

/-! Polynomial row-elimination certificates. The certificate records an
exact identity, not an oracle answer. No matrix inverse is evaluated by the
consumer, and all face solutions may be unphysical. -/
namespace Maths.SixSpeciesClassification.GrowthRowCertificate
open ProfileARealization PositiveEquilibriumNormalization ProfileAFormalFaces
noncomputable section

structure Certificate (B : Interaction) (S : Face) (i : Fin 6) where
  scale : ℝ
  scale_positive : 0 < scale
  weights : State
  numerator : State
  weights_absent : ∀ j, j ∉ S → weights j = 0
  row_identity : ∀ j, scale * B i j + ∑ k, weights k * B k j = numerator j
  numerator_resident : ∀ j, j ∈ S → numerator j = 0

def Certificate.rateCoefficient {B : Interaction} {S : Face} {i : Fin 6}
    (c : Certificate B S i) (j : Fin 6) : ℝ :=
  (if i = j then c.scale else 0) + c.weights j

theorem Certificate.weighted_difference {B : Interaction} {S : Face} {i : Fin 6}
    (c : Certificate B S i) (r x y : State) :
    c.scale * (growth B r y i-growth B r x i) +
        ∑ k, c.weights k * (growth B r y k-growth B r x k) =
      ∑ j, c.numerator j * (y j-x j) := by
  have diff (k : Fin 6) : growth B r y k-growth B r x k =
      ∑ j, B k j*(y j-x j) := by
    simp only [growth,mul_sub,Finset.sum_sub_distrib]
    ring
  simp only [diff,← c.row_identity,add_mul,Finset.sum_add_distrib,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem Certificate.formal_expansion {B : Interaction} {S : Face} {i : Fin 6}
    (c : Certificate B S i) (r x : State) (hB : RealizesCanonical B) :
    c.scale * formalRate B r S i =
      ∑ j, (c.rateCoefficient j * growth B r x j-c.numerator j*x j) := by
  have hz : ∑ k, c.weights k * growth B r (formalFace B r S) k = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k ∈ S
    · rw [formalFace_resident B r hB S k hk,mul_zero]
    · rw [c.weights_absent k hk,zero_mul]
  have hx : ∑ j, c.numerator j*formalFace B r S j = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j ∈ S
    · rw [c.numerator_resident j hj,zero_mul]
    · rw [formalFace_absent B r S j hj,mul_zero]
  have h := c.weighted_difference r x (formalFace B r S)
  simp only [mul_sub,Finset.sum_sub_distrib,hz,hx,zero_sub] at h
  change c.scale * formalRate B r S i - c.scale * growth B r x i +
    -(∑ k, c.weights k*growth B r x k) = _ at h
  simp only [Certificate.rateCoefficient,add_mul,ite_mul,zero_mul,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]
  linarith

/-- Positive row scales preserve the exact certificate. Dividing each
resident weight by its own row scale retains the original species speeds. -/
def Certificate.rowScale {B : Interaction} {S : Face} {i : Fin 6}
    (c : Certificate B S i) (d : State) (hd : ∀ j, 0 < d j) :
    Certificate (fun j k => d j * B j k) S i where
  scale := c.scale / d i
  scale_positive := div_pos c.scale_positive (hd i)
  weights := fun j => c.weights j / d j
  numerator := c.numerator
  weights_absent := by
    intro j hj
    rw [c.weights_absent j hj,zero_div]
  row_identity := by
    intro j
    have one (a : ℝ) (k : Fin 6) : a / d k * (d k * B k j) = a * B k j := by
      field_simp [(hd k).ne']
    simp only [one]
    exact c.row_identity j
  numerator_resident := c.numerator_resident

theorem Certificate.rowScale_rateCoefficient {B : Interaction} {S : Face} {i : Fin 6}
    (c : Certificate B S i) (d : State) (hd : ∀ j, 0 < d j) (j : Fin 6) :
    (c.rowScale d hd).rateCoefficient j = c.rateCoefficient j / d j := by
  by_cases hij : i = j
  · subst j
    simp only [Certificate.rateCoefficient,Certificate.rowScale,ite_true,add_div]
  · simp only [Certificate.rateCoefficient,Certificate.rowScale,hij,ite_false,zero_add]

theorem Certificate.common_resident_difference {B : Interaction} {S : Face} {i : Fin 6}
    (c : Certificate B S i) (r x y : State)
    (hx : ∀ j ∈ S, growth B r x j = 0)
    (hy : ∀ j ∈ S, growth B r y j = 0) :
    c.scale * (growth B r y i-growth B r x i) =
      ∑ j, c.numerator j * (y j-x j) := by
  have hz : ∑ k, c.weights k * (growth B r y k-growth B r x k) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k ∈ S
    · rw [hy k hk,hx k hk,sub_self,mul_zero]
    · rw [c.weights_absent k hk,zero_mul]
  simpa only [hz,add_zero] using c.weighted_difference r x y

inductive CoefficientSign
  | zero | positive | negative | unknown
  deriving DecidableEq

def HasSign : CoefficientSign → ℝ → Prop
  | .zero, x => x = 0
  | .positive, x => 0 < x
  | .negative, x => x < 0
  | .unknown, _ => True

theorem HasSign.div_positive {s : CoefficientSign} {x d : ℝ}
    (h : HasSign s x) (hd : 0 < d) : HasSign s (x/d) := by
  cases s with
  | zero =>
    change x = 0 at h
    change x/d = 0
    rw [h,zero_div]
  | positive => exact div_pos h hd
  | negative => exact div_neg_of_neg_of_pos h hd
  | unknown => trivial

theorem Certificate.rowScale_signs {B : Interaction} {S : Face} {i : Fin 6}
    (c : Certificate B S i) (d : State) (hd : ∀ j, 0 < d j)
    (rateSign numeratorSign : Fin 6 → CoefficientSign)
    (hrate : ∀ j, HasSign (rateSign j) (c.rateCoefficient j))
    (hnum : ∀ j, HasSign (numeratorSign j) (c.numerator j)) :
    (∀ j, HasSign (rateSign j) ((c.rowScale d hd).rateCoefficient j)) ∧
      ∀ j, HasSign (numeratorSign j) ((c.rowScale d hd).numerator j) := by
  refine ⟨?_,hnum⟩
  intro j
  rw [c.rowScale_rateCoefficient]
  exact (hrate j).div_positive (hd j)

end
end Maths.SixSpeciesClassification.GrowthRowCertificate
