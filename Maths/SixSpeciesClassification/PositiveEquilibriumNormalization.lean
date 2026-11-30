import Maths.Counterexample.Counterexample
import Maths.SixSpeciesClassification.ResidentMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Positive-equilibrium normalization for a finite Lotka--Volterra system.
The change of populations is a genuine ODE conjugacy only when the positive,
species-dependent row speeds are retained. No arbitrary row scaling of a
vector field is asserted to preserve its trajectories or permanence. -/
namespace Maths.SixSpeciesClassification.PositiveEquilibriumNormalization
noncomputable section

variable {ι : Type*} [Fintype ι]

def growth (B : ι → ι → ℝ) (r x : ι → ℝ) (i : ι) : ℝ :=
  r i + ∑ j, B i j * x j

def coordinates (q x : ι → ℝ) (i : ι) : ℝ := x i / q i

def populations (q u : ι → ℝ) (i : ι) : ℝ := q i * u i

def speed (B : ι → ι → ℝ) (q : ι → ℝ) (i : ι) : ℝ := -B i i * q i

def interaction (B : ι → ι → ℝ) (q : ι → ℝ) (i j : ι) : ℝ :=
  B i j * q j / speed B q i

def intrinsic (B : ι → ι → ℝ) (q : ι → ℝ) (i : ι) : ℝ :=
  -∑ j, interaction B q i j

def normalizedGrowth (B : ι → ι → ℝ) (q u : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, interaction B q i j * (u j - 1)

def field (B : ι → ι → ℝ) (r x : ι → ℝ) (i : ι) : ℝ := x i * growth B r x i

def normalizedField (B : ι → ι → ℝ) (q u : ι → ℝ) (i : ι) : ℝ :=
  u i * speed B q i * normalizedGrowth B q u i

/-- The generic per-capita expression agrees exactly with the existing
six-species definition used by the permanence statement. -/
theorem growth_fin_six (B : Maths.Counterexample.Interaction)
    (r x : Maths.Counterexample.State) (i : Fin 6) :
    growth B r x i = Maths.Counterexample.perCapita B r x i := rfl

omit [Fintype ι] in
theorem speed_positive (B : ι → ι → ℝ) (q : ι → ℝ)
    (hdiag : ∀ i, B i i < 0) (hq : ∀ i, 0 < q i) (i : ι) : 0 < speed B q i :=
  mul_pos (neg_pos.mpr (hdiag i)) (hq i)

omit [Fintype ι] in
theorem coordinates_populations (q u : ι → ℝ) (hq : ∀ i, 0 < q i) :
    coordinates q (populations q u) = u := by
  funext i
  simp [coordinates, populations, (hq i).ne']

omit [Fintype ι] in
theorem populations_coordinates (q x : ι → ℝ) (hq : ∀ i, 0 < q i) :
    populations q (coordinates q x) = x := by
  funext i
  change q i * (x i / q i) = x i
  field_simp [(hq i).ne']

omit [Fintype ι] in
theorem coordinates_equilibrium (q : ι → ℝ) (hq : ∀ i, 0 < q i) :
    coordinates q q = fun _ => 1 := by
  funext i
  simp [coordinates, (hq i).ne']

omit [Fintype ι] in
theorem coordinates_zero_iff (q x : ι → ℝ) (hq : ∀ i, 0 < q i) (i : ι) :
    coordinates q x i = 0 ↔ x i = 0 := by
  simp [coordinates, (hq i).ne']

omit [Fintype ι] in
theorem coordinates_positive_iff (q x : ι → ℝ) (hq : ∀ i, 0 < q i) (i : ι) :
    0 < coordinates q x i ↔ 0 < x i := div_pos_iff_of_pos_right (hq i)

omit [Fintype ι] in
theorem coordinates_nonnegative_iff (q x : ι → ℝ) (hq : ∀ i, 0 < q i) (i : ι) :
    0 ≤ coordinates q x i ↔ 0 ≤ x i := by
  change 0 ≤ x i / q i ↔ 0 ≤ x i
  exact (le_div_iff₀ (hq i)).trans (by simp)

omit [Fintype ι] in
theorem diagonal_minus_one (B : ι → ι → ℝ) (q : ι → ℝ)
    (hdiag : ∀ i, B i i < 0) (hq : ∀ i, 0 < q i) (i : ι) :
    interaction B q i i = -1 := by
  have hs := (speed_positive B q hdiag hq i).ne'
  apply (div_eq_iff hs).mpr
  simp [speed]

omit [Fintype ι] in
/-- Positive column and row factors preserve every coefficient's signed
shape, including zero entries and the diagonal. -/
theorem interaction_signs (B : ι → ι → ℝ) (q : ι → ℝ)
    (hdiag : ∀ i, B i i < 0) (hq : ∀ i, 0 < q i) (i j : ι) :
    (interaction B q i j < 0 ↔ B i j < 0) ∧
    (0 < interaction B q i j ↔ 0 < B i j) ∧
    (interaction B q i j = 0 ↔ B i j = 0) := by
  have hs := speed_positive B q hdiag hq i
  have hscale : interaction B q i j * speed B q i = B i j * q j := by
    exact div_mul_cancel₀ _ hs.ne'
  constructor
  · constructor
    · intro hn
      have hprod := mul_neg_of_neg_of_pos hn hs
      rw [hscale] at hprod
      exact ((mul_neg_iff.mp hprod).resolve_left
        (fun h => (not_lt_of_ge (hq j).le) h.2)).1
    · intro hn
      have hprod := mul_neg_of_neg_of_pos hn (hq j)
      rw [← hscale] at hprod
      exact ((mul_neg_iff.mp hprod).resolve_left
        (fun h => (not_lt_of_ge hs.le) h.2)).1
  constructor
  · exact (div_pos_iff_of_pos_right hs).trans (mul_pos_iff_of_pos_right (hq j))
  · simp [interaction, hs.ne', (hq j).ne']

theorem normalized_growth_affine (B : ι → ι → ℝ) (q u : ι → ℝ) (i : ι) :
    normalizedGrowth B q u i = growth (interaction B q) (intrinsic B q) u i := by
  simp only [normalizedGrowth, growth, intrinsic, mul_sub, mul_one, Finset.sum_sub_distrib]
  ring

theorem normalized_equilibrium (B : ι → ι → ℝ) (q : ι → ℝ) (i : ι) :
    normalizedGrowth B q (fun _ => 1) i = 0 := by simp [normalizedGrowth]

/-- At a positive equilibrium the intrinsic term is fixed by the matrix. -/
theorem intrinsic_from_equilibrium (B : ι → ι → ℝ) (r q : ι → ℝ)
    (heq : ∀ i, growth B r q i = 0) (i : ι) : r i = -∑ j, B i j * q j := by
  have h := heq i
  unfold growth at h
  linarith only [h]

/-- The exact growth identity retains the fixed positive species speed. -/
theorem growth_normalization (B : ι → ι → ℝ) (r q x : ι → ℝ)
    (hdiag : ∀ i, B i i < 0) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (i : ι) :
    growth B r x i = speed B q i * normalizedGrowth B q (coordinates q x) i := by
  have hs := (speed_positive B q hdiag hq i).ne'
  have term (j : ι) : speed B q i *
      (interaction B q i j * (coordinates q x j - 1)) = B i j * x j - B i j * q j := by
    unfold interaction coordinates
    field_simp [hs, (hq j).ne']
  rw [normalizedGrowth, Finset.mul_sum]
  simp_rw [term]
  rw [Finset.sum_sub_distrib]
  unfold growth
  rw [intrinsic_from_equilibrium B r q heq i]
  ring

/-- These are the vector fields related by coordinate conjugacy. The
normalized one is the diagonal-speed field, not the unit-speed field. -/
theorem field_normalization (B : ι → ι → ℝ) (r q x : ι → ℝ)
    (hdiag : ∀ i, B i i < 0) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (i : ι) :
    field B r x i / q i = normalizedField B q (coordinates q x) i := by
  unfold field normalizedField
  rw [growth_normalization B r q x hdiag hq heq i]
  unfold coordinates
  ring

theorem growth_zero_iff (B : ι → ι → ℝ) (r q x : ι → ℝ)
    (hdiag : ∀ i, B i i < 0) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (i : ι) :
    growth B r x i = 0 ↔ normalizedGrowth B q (coordinates q x) i = 0 := by
  rw [growth_normalization B r q x hdiag hq heq i]
  simp [(speed_positive B q hdiag hq i).ne']

theorem growth_nonpositive_iff (B : ι → ι → ℝ) (r q x : ι → ℝ)
    (hdiag : ∀ i, B i i < 0) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (i : ι) :
    growth B r x i ≤ 0 ↔ normalizedGrowth B q (coordinates q x) i ≤ 0 := by
  rw [growth_normalization B r q x hdiag hq heq i]
  have hs := speed_positive B q hdiag hq i
  exact ⟨fun h => nonpos_of_mul_nonpos_right h hs,
    fun h => mul_nonpos_of_nonneg_of_nonpos hs.le h⟩

/-- Every resident-zero equation on a prescribed support is equivalent. -/
theorem resident_zero_iff (B : ι → ι → ℝ) (r q x : ι → ℝ) (support : Set ι)
    (hdiag : ∀ i, B i i < 0) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) :
    (∀ i ∈ support, growth B r x i = 0) ↔
      (∀ i ∈ support, normalizedGrowth B q (coordinates q x) i = 0) := by
  exact forall_congr' fun i => forall_congr' fun _ => growth_zero_iff B r q x hdiag hq heq i

/-- An actual physical equilibrium on a prescribed face is physical on the
same face after normalization, with all resident equations equivalent. -/
theorem physical_support_iff (B : ι → ι → ℝ) (r q x : ι → ℝ) (support : Set ι)
    (hdiag : ∀ i, B i i < 0) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) :
    ((∀ i ∈ support, 0 < x i) ∧ (∀ i ∉ support, x i = 0) ∧
      (∀ i ∈ support, growth B r x i = 0)) ↔
    ((∀ i ∈ support, 0 < coordinates q x i) ∧
      (∀ i ∉ support, coordinates q x i = 0) ∧
      (∀ i ∈ support, normalizedGrowth B q (coordinates q x) i = 0)) := by
  constructor
  · rintro ⟨hpos, habsent, hresident⟩
    exact ⟨fun i hi => (coordinates_positive_iff q x hq i).mpr (hpos i hi),
      fun i hi => (coordinates_zero_iff q x hq i).mpr (habsent i hi),
      (resident_zero_iff B r q x support hdiag hq heq).mp hresident⟩
  · rintro ⟨hpos, habsent, hresident⟩
    exact ⟨fun i hi => (coordinates_positive_iff q x hq i).mp (hpos i hi),
      fun i hi => (coordinates_zero_iff q x hq i).mp (habsent i hi),
      (resident_zero_iff B r q x support hdiag hq heq).mpr hresident⟩

/-- The coordinate map takes derivatives to the diagonal-speed ODE and
back, at the same time parameter. No common time-rescaling is claimed. -/
theorem ode_derivative_iff (B : ι → ι → ℝ) (r q : ι → ℝ) (x : ℝ → ι → ℝ)
    (hdiag : ∀ i, B i i < 0) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (t : ℝ) (i : ι) :
    HasDerivAt (fun s => x s i) (field B r (x t) i) t ↔
      HasDerivAt (fun s => coordinates q (x s) i)
        (normalizedField B q (coordinates q (x t)) i) t := by
  have hfield := field_normalization B r q (x t) hdiag hq heq i
  constructor
  · intro h
    have hd := h.div_const (q i)
    simpa only [coordinates, hfield] using hd
  · intro h
    have hd := h.const_mul (q i)
    have hprod : q i * normalizedField B q (coordinates q (x t)) i = field B r (x t) i := by
      rw [← hfield]
      field_simp [(hq i).ne']
    have hfun : (fun s => q i * coordinates q (x s) i) = fun s => x s i := by
      funext s
      change q i * (x s i / q i) = x s i
      field_simp [(hq i).ne']
    rw [hfun, hprod] at hd
    exact hd

/-- The same-time ODE equivalence holds on any chosen time set. -/
theorem ode_on_iff (B : ι → ι → ℝ) (r q : ι → ℝ) (x : ℝ → ι → ℝ)
    (hdiag : ∀ i, B i i < 0) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (times : Set ℝ) :
    (∀ t ∈ times, ∀ i, HasDerivAt (fun s => x s i) (field B r (x t) i) t) ↔
      (∀ t ∈ times, ∀ i, HasDerivAt (fun s => coordinates q (x s) i)
        (normalizedField B q (coordinates q (x t)) i) t) := by
  exact forall_congr' fun t => forall_congr' fun _ => forall_congr' fun i =>
    ode_derivative_iff B r q x hdiag hq heq t i

/-- The row speed is constant across all communities of a weighted mixture.
Weights may be arbitrary: the identity does not require normalization. -/
theorem weighted_growth_normalization {κ : Type*} [Fintype κ]
    (B : ι → ι → ℝ) (r q : ι → ℝ) (x : κ → ι → ℝ) (weight : κ → ℝ)
    (hdiag : ∀ i, B i i < 0) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (i : ι) :
    (∑ a, weight a * growth B r (x a) i) =
      speed B q i * ∑ a, weight a * normalizedGrowth B q (coordinates q (x a)) i := by
  simp_rw [growth_normalization B r q _ hdiag hq heq i]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem weighted_nonpositive_iff {κ : Type*} [Fintype κ]
    (B : ι → ι → ℝ) (r q : ι → ℝ) (x : κ → ι → ℝ) (weight : κ → ℝ)
    (hdiag : ∀ i, B i i < 0) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) :
    (∀ i, (∑ a, weight a * growth B r (x a) i) ≤ 0) ↔
      (∀ i, (∑ a, weight a * normalizedGrowth B q (coordinates q (x a)) i) ≤ 0) := by
  apply forall_congr'
  intro i
  rw [weighted_growth_normalization B r q x weight hdiag hq heq i]
  have hs := speed_positive B q hdiag hq i
  exact ⟨fun h => nonpos_of_mul_nonpos_right h hs,
    fun h => mul_nonpos_of_nonneg_of_nonpos hs.le h⟩

/-- For measure means too, the row speed is a fixed positive constant.
This is a normalization identity, not an invariant-measure existence or
boundary-decomposition theorem. -/
theorem integral_growth_normalization {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (B : ι → ι → ℝ) (r q : ι → ℝ) (x : X → ι → ℝ)
    (hdiag : ∀ i, B i i < 0) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (i : ι) :
    (∫ a, growth B r (x a) i ∂μ) =
      speed B q i * ∫ a, normalizedGrowth B q (coordinates q (x a)) i ∂μ := by
  simp_rw [growth_normalization B r q _ hdiag hq heq i]
  exact MeasureTheory.integral_const_mul _ _

theorem integral_growth_zero_iff {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (B : ι → ι → ℝ) (r q : ι → ℝ) (x : X → ι → ℝ)
    (hdiag : ∀ i, B i i < 0) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (i : ι) :
    (∫ a, growth B r (x a) i ∂μ) = 0 ↔
      (∫ a, normalizedGrowth B q (coordinates q (x a)) i ∂μ) = 0 := by
  rw [integral_growth_normalization μ B r q x hdiag hq heq i]
  simp [(speed_positive B q hdiag hq i).ne']

theorem integral_growth_nonpositive_iff {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (B : ι → ι → ℝ) (r q : ι → ℝ) (x : X → ι → ℝ)
    (hdiag : ∀ i, B i i < 0) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (i : ι) :
    (∫ a, growth B r (x a) i ∂μ) ≤ 0 ↔
      (∫ a, normalizedGrowth B q (coordinates q (x a)) i ∂μ) ≤ 0 := by
  rw [integral_growth_normalization μ B r q x hdiag hq heq i]
  have hs := speed_positive B q hdiag hq i
  exact ⟨fun h => nonpos_of_mul_nonpos_right h hs,
    fun h => mul_nonpos_of_nonneg_of_nonpos hs.le h⟩

end
end Maths.SixSpeciesClassification.PositiveEquilibriumNormalization
