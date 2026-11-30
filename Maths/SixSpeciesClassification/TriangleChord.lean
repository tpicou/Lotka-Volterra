import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact diagonal stability for a negative triangle containing two reciprocal pairs. -/

namespace Maths.SixSpeciesClassification.TriangleChord

/-- Minus the weighted population-displacement quadratic form for the normalized
triangle with rows `(-1,-h,-L)`, `(1,-1,-k)`, and `(0,1,-1)`. -/
def form (d e f h k L x y z : ℝ) : ℝ :=
  d * x * (x + h * y + L * z) + e * y * (y - x + k * z) + f * z * (z - y)

/-- Existence of a strict diagonal quadratic certificate on all real displacements. -/
def HasStrictWeights (h k L : ℝ) : Prop :=
  ∃ d e f : ℝ, 0 < d ∧ 0 < e ∧ 0 < f ∧
    ∀ x y z : ℝ, x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 → 0 < form d e f h k L x y z

private theorem zero_chord (h k x y z : ℝ) :
    form 1 h (h * k) h k 0 x y z = x ^ 2 + h * y ^ 2 + h * k * z ^ 2 := by
  unfold form
  ring

/-- At the threshold the normalized quadratic form is one square. -/
theorem threshold_square (u v x y z : ℝ) :
    form 1 ((u + 1) ^ 2) (((u + 1) * (v + 1)) ^ 2) (u ^ 2 - 1) (v ^ 2 - 1)
      (2 * (u + 1) * (v + 1)) x y z =
      (x - (u + 1) * y + (u + 1) * (v + 1) * z) ^ 2 := by
  unfold form
  ring

private theorem interpolate (h k H e f t x y z : ℝ) :
    form 1 ((1-t) * h + t * e) ((1-t) * (h*k) + t * f) h k (t*H) x y z =
      (1-t) * form 1 h (h*k) h k 0 x y z + t * form 1 e f h k H x y z := by
  unfold form
  ring

private theorem start_pos {h k x y z : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) : 0 < form 1 h (h*k) h k 0 x y z := by
  rw [zero_chord]
  rcases hne with hx | hy | hz
  · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx)
      (mul_nonneg hh.le (sq_nonneg y))) (mul_nonneg (mul_pos hh hk).le (sq_nonneg z))
  · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (sq_nonneg x)
      (mul_pos hh (sq_pos_of_ne_zero hy))) (mul_nonneg (mul_pos hh hk).le (sq_nonneg z))
  · exact add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg x) (mul_nonneg hh.le (sq_nonneg y)))
      (mul_pos (mul_pos hh hk) (sq_pos_of_ne_zero hz))

/-- The two trial displacements cancel the contributions of the second and
third weights; their total cost has exactly the sign of the threshold gap. -/
theorem trial_identity {u v t : ℝ} (ht : u * t ^ 2 = v ^ 2 + (u+1)*v)
    (d e f L : ℝ) :
    form d e f (u^2-1) (v^2-1) L (-((u+1)*v)) 1 1 +
      form d e f (u^2-1) (v^2-1) L ((u+1)*t) t 0 =
      d * ((u+1)*v) * (2*(u+1)*(v+1)-L) := by
  unfold form
  linear_combination (d*(u+1)^2-e) * ht

/-- Sharpness of the triangle gain threshold, with the positive square roots
specified by their values and algebraic identities. -/
theorem strict_iff {h k L u v : ℝ} (hh : 0 < h) (hk : 0 < k) (hL : 0 ≤ L)
    (hu : 0 < u) (hv : 0 < v) (hu2 : u^2 = 1+h) (hv2 : v^2 = 1+k) :
    HasStrictWeights h k L ↔ L < 2*(u+1)*(v+1) := by
  have hrep : h = u^2-1 := by linarith
  have krep : k = v^2-1 := by linarith
  have hH : 0 < 2*(u+1)*(v+1) := by positivity
  constructor
  · rintro ⟨d,e,f,hd,_,_,cert⟩
    let t := Real.sqrt ((v^2+(u+1)*v)/u)
    have ht : u * t^2 = v^2+(u+1)*v := by
      dsimp [t]
      rw [Real.sq_sqrt (by positivity)]
      field_simp
    have hfirst := cert (-((u+1)*v)) 1 1 (Or.inr (Or.inl one_ne_zero))
    have htpos : 0 < t := Real.sqrt_pos.2 (by positivity)
    have hsecond := cert ((u+1)*t) t 0 (Or.inr (Or.inl htpos.ne'))
    rw [hrep,krep] at hfirst hsecond
    have hgap := add_pos hfirst hsecond
    rw [trial_identity ht] at hgap
    exact sub_pos.mp ((mul_pos_iff_of_pos_left (mul_pos hd (mul_pos (by positivity) hv))).mp hgap)
  · intro hlt
    let t := L/(2*(u+1)*(v+1))
    have ht : 0 ≤ t := div_nonneg hL hH.le
    have ht1 : t < 1 := (div_lt_one hH).2 hlt
    have hfrac : t*(2*(u+1)*(v+1)) = L := by
      exact div_mul_cancel₀ _ hH.ne'
    refine ⟨1, (1-t)*h+t*(u+1)^2, (1-t)*(h*k)+t*((u+1)*(v+1))^2,
      zero_lt_one, ?_, ?_, ?_⟩
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht1) hh) (mul_nonneg ht (sq_nonneg _))
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht1) (mul_pos hh hk)) (mul_nonneg ht (sq_nonneg _))
    · intro x y z hne
      rw [← hfrac, interpolate]
      refine add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht1) (start_pos hh hk hne)) (mul_nonneg ht ?_)
      rw [hrep,krep,threshold_square]
      exact sq_nonneg _

/-- The normalized triangle admits a strict Volterra diagonal certificate
exactly below this dimensionless gain. Equality is included on the obstruction side. -/
theorem sharp_triangle {h k L : ℝ} (hh : 0 < h) (hk : 0 < k) (hL : 0 ≤ L) :
    HasStrictWeights h k L ↔
      L < 2*(1+Real.sqrt (1+h))*(1+Real.sqrt (1+k)) := by
  simpa only [add_comm (Real.sqrt (1+h)) 1, add_comm (Real.sqrt (1+k)) 1] using
    (strict_iff hh hk hL (Real.sqrt_pos.2 (by linarith : 0 < 1+h))
      (Real.sqrt_pos.2 (by linarith : 0 < 1+k))
      (Real.sq_sqrt (by linarith : 0 ≤ 1+h)) (Real.sq_sqrt (by linarith : 0 ≤ 1+k)))

/-- The two equations at a loop vertex held at its equilibrium force the signed
displacements of both neighbors to vanish.  A zero reverse coefficient allows
the distinguished vertex to be the source of the one-way chord. -/
theorem pinned_neighbors {P Q a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (kernelRow : P + Q = 0) (growthRow : a*P - b*Q = 0) : P = 0 ∧ Q = 0 := by
  have hprod : (a+b)*Q = 0 := by linear_combination a*kernelRow - growthRow
  have hQ : Q = 0 := (mul_eq_zero.mp hprod).resolve_left (add_pos_of_pos_of_nonneg ha hb).ne'
  exact ⟨by linarith, hQ⟩

/-- On a signed cycle cut at vertex zero, one branch pins the first vertex.
The null equation and the stationary growth row pin its successor. The null
equations then propagate zero around the entire finite cycle. -/
theorem critical_cycle_rigidity {n : ℕ} (x edge : ℕ → ℝ) {c a b : ℝ}
    (hedge : ∀ j, edge j ≠ 0) (ha : 0 < a) (hb : 0 ≤ b)
    (fixed : x 0 = 0)
    (kernelAtFixed : edge (n-1)*x (n-1) + edge 0*x 1 = 0)
    (growthAtFixed : a*(edge (n-1)*x (n-1)) - b*(edge 0*x 1) = 0)
    (kernel : ∀ j, j+2 < n →
      edge j*x j + edge (j+1)*x (j+2) = c*x (j+1)) :
    ∀ j, j < n → x j = 0 := by
  have h := (pinned_neighbors ha hb kernelAtFixed growthAtFixed).2
  have first : x 1 = 0 := (mul_eq_zero.mp h).resolve_left (hedge 0)
  intro j
  induction j using Nat.twoStepInduction with
  | zero => exact fun _ => fixed
  | one => exact fun _ => first
  | more j ih0 ih1 =>
    intro hj
    have row := kernel j hj
    rw [ih0 (by omega), ih1 (by omega), mul_zero, mul_zero, zero_add] at row
    exact (mul_eq_zero.mp row).resolve_left (hedge (j+1))


/-- A positive constant and nonnegative higher coefficients prove positivity
on an entire half-line; the parameter here measures displacement from its endpoint. -/
theorem positive_tail {a b c t : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : 0 ≤ t) : 0 < a + b*t + c*t^2 := by
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg ha (mul_nonneg hb ht))
    (mul_nonneg hc (sq_nonneg t))

/-- The two endpoint weights and cross term of affine weight and rate vectors
are the three Bernstein coefficients of their scalar product. -/
theorem positive_bernstein {p q r t : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (ht : 0 ≤ t) (h1 : t ≤ 1) :
    0 < (1-t)^2*p + t*(1-t)*q + t^2*r := by
  have hleft : 0 ≤ (1-t)^2*p := mul_nonneg (sq_nonneg _) hp.le
  have hmid : 0 ≤ t*(1-t)*q := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr h1)) hq.le
  by_cases hzero : t = 0
  · simpa [hzero] using hp
  · exact add_pos_of_nonneg_of_pos (add_nonneg hleft hmid) (mul_pos (sq_pos_of_ne_zero hzero) hr)

/-- Polarization identity used by the interval replay, for a single species'
weighted growth term. Summing this equality gives the vector formula. -/
theorem affine_product (p q a b t : ℝ) :
    ((1-t)*p+t*q)*((1-t)*a+t*b) =
      (1-t)^2*(p*a)+t*(1-t)*(p*b+q*a)+t^2*(q*b) := by ring

/-- On an unbounded component of the feasible parameter set, the product
of affine weights and growth numerators can be expanded about its left endpoint. -/
theorem affine_tail_product (p q a b t : ℝ) :
    (p+t*q)*(a+t*b) = p*a + (p*b+q*a)*t + q*b*t^2 := by ring


/-- If one feasible homogeneous coefficient is positive, a conic quadratic
form with nonnegative symmetric cross terms and a positive corresponding
diagonal must be positive. The indexed diagonal and off-diagonal sums can be
checked separately, so signed ordered cross coefficients need not be positive. -/
theorem conic_positive {ι κ : Type*} (vertices : Finset ι) (pairs : Finset κ)
    (α diagon : ι → ℝ) (mixed : κ → ℝ)
    (hd : ∀ i ∈ vertices, 0 ≤ α i ^ 2 * diagon i)
    (hm : ∀ i ∈ pairs, 0 ≤ mixed i)
    (hstar : ∃ i ∈ vertices, 0 < α i ∧ 0 < diagon i) :
    0 < vertices.sum (fun i => α i ^ 2 * diagon i) + pairs.sum mixed := by
  obtain ⟨i, hi, ha, hp⟩ := hstar
  apply add_pos_of_pos_of_nonneg _ (Finset.sum_nonneg hm)
  exact Finset.sum_pos' hd ⟨i,hi,mul_pos (sq_pos_of_pos ha) hp⟩

/-- A point with positive homogeneous coordinate uses at least one finite
generator with positive coefficient. -/
theorem finite_generator {ι : Type*} (vertices : Finset ι) (α origin : ι → ℝ)
    (ha : ∀ i ∈ vertices, 0 ≤ α i) (ho : ∀ i ∈ vertices, 0 ≤ origin i)
    (h : 0 < vertices.sum (fun i => α i * origin i)) :
    ∃ i ∈ vertices, 0 < α i ∧ 0 < origin i := by
  by_contra! hnone
  have hz : vertices.sum (fun i => α i * origin i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hpos : 0 < α i
    · rw [le_antisymm (hnone i hi hpos) (ho i hi), mul_zero]
    · rw [le_antisymm (le_of_not_gt hpos) (ha i hi), zero_mul]
  linarith

/-- Polarization separates the two possible orientations of a mixed ray
pair without assuming that either individual scalar product is positive. -/
theorem mixed_pair (a b p q g h : ℝ) :
    a*p*(b*h) + b*q*(a*g) = a*b*(p*h+q*g) := by ring


/-- The computational positivity criterion expressed directly for affine
prices and growth. For a nonnegative conic combination of generators, nonnegative
symmetric cross coefficients and one strictly positive occupied diagonal imply
a strictly positive aggregate price-weighted growth. -/
theorem conic_weighted_growth {ι σ : Type*} (V : Finset ι) (species : Finset σ)
    (α : ι → ℝ) (price growth : ι → σ → ℝ)
    (ha : ∀ i ∈ V, 0 ≤ α i)
    (cross : ∀ i ∈ V, ∀ j ∈ V,
      0 ≤ species.sum (fun s => price i s * growth j s + price j s * growth i s))
    (positive : ∃ i ∈ V, 0 < α i ∧ 0 < species.sum (fun s => price i s * growth i s)) :
    0 < species.sum (fun s => V.sum (fun i => α i*price i s) *
                               V.sum (fun i => α i*growth i s)) := by
  let product := fun i j => species.sum (fun s => price i s * growth j s)
  let scaled := fun i j => α i * α j * product i j
  have sum_id : species.sum (fun s => V.sum (fun i => α i*price i s) *
                                      V.sum (fun j => α j*growth j s)) =
      V.sum (fun i => V.sum (fun j => scaled i j)) := by
    simp only [scaled, product, Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro s _
    ring
  have hs (i j) (hi : i ∈ V) (hj : j ∈ V) : 0 ≤ scaled i j + scaled j i := by
    have hx := cross i hi j hj
    rw [Finset.sum_add_distrib] at hx
    calc 0 ≤ (α i * α j) * (product i j + product j i) :=
          mul_nonneg (mul_nonneg (ha i hi) (ha j hj)) hx
      _ = _ := by unfold scaled; ring
  obtain ⟨i,hi,ha_i,hdiag⟩ := positive
  have hsii : 0 < scaled i i + scaled i i := by
    have hz : 0 < scaled i i := mul_pos (mul_pos ha_i ha_i) hdiag
    exact add_pos hz hz
  have hdouble : 0 < V.sum (fun i => V.sum (fun j => scaled i j + scaled j i)) := by
    apply Finset.sum_pos'
    · intro j hj
      exact Finset.sum_nonneg (fun k hk => hs j k hj hk)
    · exact ⟨i,hi,Finset.sum_pos' (fun k hk => hs i k hi hk) ⟨i,hi,hsii⟩⟩
  simp only [Finset.sum_add_distrib] at hdouble
  have exchange : V.sum (fun i => V.sum (fun j => scaled j i)) =
      V.sum (fun i => V.sum (fun j => scaled i j)) := Finset.sum_comm
  rw [exchange] at hdouble
  rw [sum_id]
  linarith


end Maths.SixSpeciesClassification.TriangleChord

