import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic

/-! A sharp local estimate for invasion rates when exactly two species are missing,
and the resulting repulsion criterion around a circuit of such supports. -/
namespace Maths.SixSpeciesClassification.PairCycle

/-- Write a two-coordinate inverse block as ((a,b),(c,d)). At the corresponding
boundary support the rates are (-loss,gain). The positive full equilibrium has
coordinates x and y. The determinant contribution enters as a second square root. -/
theorem local_bound {a b c d loss gain x y : ℝ}
    (ha : 0 < a) (had : 0 ≤ a*d) (hdet : 0 ≤ a*d-b*c)
    (hx : x = b*gain-a*loss) (hy : y = d*gain-c*loss) :
    loss*x*(Real.sqrt (a*d)+Real.sqrt (a*d-b*c))^2 ≤ b^2*gain*y := by
  let u := Real.sqrt (a*d)
  let v := Real.sqrt (a*d-b*c)
  have hu : u^2 = a*d := Real.sq_sqrt had
  have hv : v^2 = a*d-b*c := Real.sq_sqrt hdet
  change loss*x*(u+v)^2 ≤ b^2*gain*y
  have hid : a*(b^2*gain*y - loss*x*(u+v)^2) =
      (b*u*gain - a*(u+v)*loss)^2 := by
    rw [hx, hy]
    linear_combination (-b^2*gain^2+a*b*gain*loss)*hu - (a*b*gain*loss)*hv
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left ha).mp (hid.symm ▸ sq_nonneg _))

/-- Discarding the strictly positive cross term on each edge gives a
polynomial lower bound for the product of squared denominators. -/
theorem square_envelope {ι : Type*} [Fintype ι] [Nonempty ι] (u v : ι → ℝ)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    (∏ i, ((u i)^2+(v i)^2)) < ∏ i, (u i+v i)^2 := by
  apply Finset.prod_lt_prod_of_nonempty₀ _ _ Finset.univ_nonempty
  · intro i _
    exact add_pos (sq_pos_of_pos (hu i)) (sq_pos_of_pos (hv i))
  · intro i _
    nlinarith [mul_pos (hu i) (hv i)]

/-- In a weighted mean of boundary supports the losing species can be absent
throughout while the gaining species has nonnegative mean abundance. -/
theorem local_bound_mean {a b c d loss gain x y mean : ℝ}
    (ha : 0 < a) (had : 0 ≤ a*d) (hdet : 0 ≤ a*d-b*c)
    (hx : x = b*gain-a*loss) (hy : y-mean = d*gain-c*loss)
    (hg : 0 ≤ gain) (hm : 0 ≤ mean) :
    loss*x*(Real.sqrt (a*d)+Real.sqrt (a*d-b*c))^2 ≤ b^2*gain*y := by
  exact (local_bound ha had hdet hx hy).trans
    (mul_le_mul_of_nonneg_left (sub_le_self y hm) (mul_nonneg (sq_nonneg _) hg))

/-- Raise the mass of a column with a unique positive entry until the mean in
its gain species becomes zero. All other species' means can only decrease.
Here A contains the coefficients which cancel that row at each other column. -/
theorem cancel_column {ι : Type*} [Fintype ι]
    (m A r h : ι → ℝ) {gain other weight : ℝ}
    (hg : 0 < gain) (ho : other ≤ 0) (hA : ∀ i, A i*gain = -h i)
    (hrow : (∑ i, m i*h i) + weight*gain ≤ 0) :
    (∑ i, m i*(r i+A i*other)) ≤ (∑ i, m i*r i) + weight*other := by
  have H : (∑ i, m i*A i)*gain = -(∑ i, m i*h i) := by
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => by rw [mul_assoc, hA]; ring)
  have hmass : weight ≤ ∑ i, m i*A i :=
    (mul_le_mul_iff_left₀ hg).mp (by linarith)
  simp only [mul_add, Finset.sum_add_distrib]
  apply add_le_add_right
  simpa only [← mul_assoc, ← Finset.sum_mul] using mul_le_mul_of_nonpos_right hmass ho

/-- The full-equilibrium coordinates cancel around a circuit. A strict product
bound on the local coefficient ratios makes total invasion exceed total loss. -/
theorem circuit_bound {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (x loss gain numerator denominator : ι → ℝ) (hx : ∀ i, 0 < x i)
    (hl : ∀ i, 0 ≤ loss i) (hg : ∀ i, 0 < gain i)
    (hn : ∀ i, 0 ≤ numerator i) (hd : ∀ i, 0 ≤ denominator i)
    (hlocal : ∀ i, loss i*x i*denominator i ≤ numerator i*gain i*x (σ i))
    (hstrict : (∏ i, numerator i) < ∏ i, denominator i) :
    (∏ i, loss i) < ∏ i, gain i := by
  have bound := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => mul_nonneg (mul_nonneg (hl i) (hx i).le) (hd i)) (fun i _ => hlocal i)
  simp only [Finset.prod_mul_distrib, Equiv.prod_comp σ] at bound
  have xp : 0 < ∏ i, x i := Finset.prod_pos (fun i _ => hx i)
  have gp : 0 < ∏ i, gain i := Finset.prod_pos (fun i _ => hg i)
  have dp : 0 < ∏ i, denominator i :=
    lt_of_le_of_lt (Finset.prod_nonneg (fun i _ => hn i)) hstrict
  have reordered : (∏ i, loss i)*(∏ i, denominator i)*(∏ i, x i) ≤
      (∏ i, numerator i)*(∏ i, gain i)*(∏ i, x i) := by
    convert bound using 1; ring
  have cancel := (mul_le_mul_iff_left₀ xp).mp reordered
  apply (mul_lt_mul_iff_left₀ dp).mp
  exact cancel.trans_lt (by simpa [mul_comm] using mul_lt_mul_of_pos_right hstrict gp)

/-- Positive occupation masses on all the ring supports cannot make each
species' weighted mean invasion nonpositive when the ring product repels. -/
theorem circuit_repels {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (mass loss gain : ι → ℝ) (hm : ∀ i, 0 < mass i) (hg : ∀ i, 0 ≤ gain i)
    (hr : (∏ i, loss i) < ∏ i, gain i) :
    ∃ i, mass (σ i)*loss (σ i) < mass i*gain i := by
  by_contra! h
  have H := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => mul_nonneg (hm i).le (hg i)) (fun i _ => h i)
  simp only [Finset.prod_mul_distrib, Equiv.prod_comp σ] at H
  exact (not_le_of_gt hr) ((mul_le_mul_iff_right₀ (Finset.prod_pos (fun i _ => hm i))).mp H)

end Maths.SixSpeciesClassification.PairCycle
