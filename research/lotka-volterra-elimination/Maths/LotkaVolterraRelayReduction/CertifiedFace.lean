import Maths.LotkaVolterraRelayReduction.SelectivePersistence
import Maths.Counterexample.Connections

/-! Rational certificates for the dynamics on a single connection face.
The index `l` denotes the species lost at the next saddle. -/
namespace Maths.LotkaVolterraRelayReduction.CertifiedFace
open Set Filter Topology Function
open Maths.SixSpeciesClassification.ResidentMeanBridge
open Maths.Counterexample
open RelayChain.BoxFlow

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coefficients on the union face, including its unique losing species. -/
structure Input (ι : Type*) where
  A : ι → ι → ℚ
  r : ι → ℚ
  loser : ι
  cap : ι → ℚ
  weight : ι → ℚ
  loss : ι → ℚ
  /-- A combination of resident rows for each possible support. -/
  dual : Finset ι → ι → ℚ
  /-- Infeasible supports can be ruled out by a strict contradiction. -/
  reject : Finset ι → Bool

namespace Input
variable (D : Input ι)
def target := Finset.univ.erase D.loser
def coeff (T : Finset ι) (i : ι) : ℚ :=
  (if D.reject T then 0 else D.weight i) - (if i ∈ T then D.dual T i else 0)
def intercept (v : ι → ℚ) := ∑ i, v i * D.r i
def slope (v : ι → ℚ) (j : ι) := ∑ i, v i * D.A i j

/-- Each test is an equality or inequality of finite rational expressions. -/
def Valid : Prop :=
  (∀ i, 0 < D.cap i ∧ D.r i + D.A i i * D.cap i +
    ∑ j ∈ Finset.univ.erase i, max 0 (D.A i j) * D.cap j ≤ 0) ∧
  D.target.Nonempty ∧ D.weight D.loser = 0 ∧ (∀ i ∈ D.target, 0 < D.weight i) ∧
  (∀ T : Finset ι, ¬ D.target ⊆ T →
    (0 ≤ D.intercept (D.coeff T)) ∧ (∀ j ∈ T, 0 ≤ D.slope (D.coeff T) j) ∧
    (0 < D.intercept (D.coeff T) ∨ ∃ j ∈ T, 0 < D.slope (D.coeff T) j)) ∧
  D.loss D.loser = 1 ∧ D.intercept D.loss < 0 ∧ ∀ j, D.slope D.loss j ≤ 0

instance : Decidable D.Valid := by unfold Valid; infer_instance

noncomputable def rate (x : ι → ℝ) := affineGrowth (fun i j => (D.A i j : ℝ))
  (fun i => (D.r i : ℝ)) x
noncomputable def field (x : ι → ℝ) : ι → ℝ := fun i => x i * D.rate x i
def upper (i : ι) : ℝ := D.cap i

omit [DecidableEq ι] in
theorem weighted (v : ι → ℚ) (x : ι → ℝ) :
    ∑ i, (v i : ℝ) * D.rate x i =
      (D.intercept v : ℝ) + ∑ j, (D.slope v j : ℝ) * x j := by
  simp only [rate,affineGrowth,intercept,slope,Rat.cast_sum,Rat.cast_mul,mul_add,
    Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_mul,mul_assoc]
  congr 1
  exact Finset.sum_comm

def Caps : Prop := ∀ i, 0 < D.cap i ∧ D.r i + D.A i i * D.cap i +
    ∑ j ∈ Finset.univ.erase i, max 0 (D.A i j) * D.cap j ≤ 0

instance : Decidable D.Caps := by unfold Caps; infer_instance

def capRate (i : ι) : ℚ := D.r i + D.A i i * D.cap i +
  ∑ j ∈ Finset.univ.erase i, max 0 (D.A i j) * D.cap j

theorem rate_at_cap (x : ι → ℝ) (hx : x ∈ Icc 0 D.upper) (i : ι)
    (hi : x i = D.upper i) : D.rate x i ≤ (D.capRate i : ℝ) := by
  simp only [capRate,Rat.cast_add,Rat.cast_sum,Rat.cast_mul]
  change D.rate x i ≤ (D.r i : ℝ) + (D.A i i : ℝ)*D.upper i +
    ∑ j ∈ Finset.univ.erase i, ((max 0 (D.A i j) : ℚ) : ℝ)*D.upper j
  unfold rate affineGrowth
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),hi,← add_assoc]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro j _
  calc
    _ ≤ ((max 0 (D.A i j) : ℚ) : ℝ) * x j :=
      mul_le_mul_of_nonneg_right (Rat.cast_le.mpr (le_max_right (0:ℚ) (D.A i j))) (hx.1 j)
    _ ≤ _ := mul_le_mul_of_nonneg_left (hx.2 j) (by exact_mod_cast le_max_left (0:ℚ) (D.A i j))

theorem inward (caps : D.Caps) (x : ι → ℝ) (hx : x ∈ Icc 0 D.upper) (i : ι)
    (hi : x i = D.upper i) : D.field x i ≤ 0 := by
  apply mul_nonpos_of_nonneg_of_nonpos (hx.1 i)
  exact (D.rate_at_cap x hx i hi).trans (by exact_mod_cast (show D.capRate i ≤ 0 from (caps i).2))

theorem model_of_caps (caps : D.Caps) : Nonempty (Model D.field D.upper) := by
  apply exists_model
  · apply contDiff_pi.mpr
    intro i
    unfold field rate affineGrowth
    fun_prop
  · intro i
    change (0:ℝ) ≤ (D.cap i : ℝ)
    exact_mod_cast (caps i).1.le
  · intro _ _ _ h
    simp [field,h]
  · exact D.inward caps

theorem model_exists (ok : D.Valid) : Nonempty (Model D.field D.upper) := D.model_of_caps ok.1

/-- A rational separating row on each support proves the real weighted
invasion inequality for every feasible equilibrium on that support. -/
theorem face_weights (ok : D.Valid) :
    SelectivePersistence.FaceWeights (fun i j => (D.A i j : ℝ)) (fun i => (D.r i : ℝ))
      D.target (fun i => (D.weight i : ℝ)) := by
  intro T missing u resident outside
  obtain ⟨base,slopes,strict⟩ := ok.2.2.2.2.1 T missing
  have nonneg (j : ι) : 0 ≤ (D.slope (D.coeff T) j : ℝ) * u j := by
    by_cases hj : j ∈ T
    · exact mul_nonneg (by exact_mod_cast slopes j hj) (resident j hj).1.le
    · simp [outside j hj]
  have pos : 0 < ∑ i, (D.coeff T i : ℝ) * D.rate u i := by
    rw [D.weighted]
    rcases strict with h | ⟨j,hj,h⟩
    · exact add_pos_of_pos_of_nonneg (by exact_mod_cast h) (Finset.sum_nonneg fun i _ => nonneg i)
    · exact add_pos_of_nonneg_of_pos (by exact_mod_cast base) (Finset.sum_pos'
        (fun i _ => nonneg i) ⟨j,Finset.mem_univ _,mul_pos (by exact_mod_cast h) (resident j hj).1⟩)
  have erase (i : ι) : (D.coeff T i : ℝ) * D.rate u i =
      if D.reject T then 0 else (D.weight i : ℝ) * D.rate u i := by
    by_cases hi : i ∈ T
    · have h : D.rate u i = 0 := (resident i hi).2
      simp [h]
    · cases h : D.reject T <;> simp [coeff,h,hi]
  simp_rw [erase] at pos
  cases h : D.reject T
  · simp only [h,Bool.false_eq_true,ite_false] at pos
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ D.loser),ok.2.2.1] at pos
    change 0 < ∑ i : D.target, (D.weight i : ℝ) * D.rate u i
    rw [Finset.sum_coe_sort D.target (fun i => (D.weight i : ℝ) * D.rate u i)]
    simpa only [target,Rat.cast_zero,zero_mul,zero_add] using pos
  · simp [h] at pos

/-- Finite face checks independent of the choice of persistence weights. -/
def Auxiliary : Prop :=
  D.Caps ∧ D.target.Nonempty ∧ D.loss D.loser = 1 ∧
    D.intercept D.loss < 0 ∧ ∀ j, D.slope D.loss j ≤ 0

instance : Decidable D.Auxiliary := by unfold Auxiliary; infer_instance

structure Conditions : Prop where
  caps : D.Caps
  target_nonempty : D.target.Nonempty
  loss_one : D.loss D.loser = 1
  loss_neg : D.intercept D.loss < 0
  loss_slopes : ∀ j, D.slope D.loss j ≤ 0
  persistence : ∃ w : D.target → ℝ, (∀ i, 0 < w i) ∧
    SelectivePersistence.FaceWeights (fun i j => (D.A i j : ℝ)) (fun i => (D.r i : ℝ))
      D.target w

theorem conditions (ok : D.Valid) : D.Conditions :=
  ⟨ok.1, ok.2.1, ok.2.2.2.2.2.1, ok.2.2.2.2.2.2.1, ok.2.2.2.2.2.2.2,
    fun i => (D.weight i : ℝ), fun i => Rat.cast_pos.mpr (ok.2.2.2.1 i i.property),
    D.face_weights ok⟩

theorem target_persists_of_conditions (ok : D.Conditions) (M : Model D.field D.upper) :
    ∃ d > (0:ℝ), ∀ z : Box D.upper, (∀ i ∈ D.target, 0 < z.val i) →
      ∀ᶠ t : ℝ in atTop, ∀ i ∈ D.target, d ≤ (M.flow t z).val i := by
  obtain ⟨w, positive, weights⟩ := ok.persistence
  exact SelectivePersistence.box_persistence _ _ _ D.target ok.target_nonempty w positive weights M

theorem target_persists (ok : D.Valid) (M : Model D.field D.upper) :
    ∃ d > (0:ℝ), ∀ z : Box D.upper, (∀ i ∈ D.target, 0 < z.val i) →
      ∀ᶠ t : ℝ in atTop, ∀ i ∈ D.target, d ≤ (M.flow t z).val i :=
  D.target_persists_of_conditions (D.conditions ok) M

omit [DecidableEq ι] in
/-- Exact scalar evolution on the compact face, including initial boundary points. -/
theorem coordinate_pos (M : Model D.field D.upper) (z : Box D.upper)
    (i : ι) (pos : 0 < z.val i) {t : ℝ} (ht : 0 ≤ t) : 0 < (M.flow t z).val i := by
  let path := fun t => (M.flow t z).val
  have cont : Continuous path := continuous_subtype_val.comp
    (M.continuous.comp (continuous_id.prodMk (continuous_const (y := z))))
  have growthCont : Continuous (fun t => D.rate (path t) i) := by
    unfold rate affineGrowth
    fun_prop
  have evolution := Maths.SixSpeciesClassification.TerminalTrap.coordinate_evolution
    (fun t => path t i) (fun t => D.rate (path t) i)
    ((continuous_apply i).comp cont) growthCont ht
    (fun t h => hasDerivAt_pi.mp (M.deriv z t h.1) i)
  change 0 < path t i
  rw [evolution]
  exact mul_pos (by simpa [path,M.zero] using pos) (Real.exp_pos _)

/-- With finite invasion and log-loss certificates, the losing population
decays exponentially on the actual trajectory from every positive face state. -/
theorem exponential_loss_of_conditions (ok : D.Conditions) (M : Model D.field D.upper) (z : Box D.upper)
    (positive : ∀ i, 0 < z.val i) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ᶠ t : ℝ in atTop, (M.flow t z).val D.loser ≤ C * Real.exp (-(δ*t)) := by
  let x := fun t => (M.flow t z).val
  let w := fun i => (D.loss i : ℝ)
  let L := fun t => ∑ i, w i * Real.log (x t i)
  let b : ℝ := D.intercept D.loss
  have hb : b < 0 := by dsimp [b]; exact_mod_cast ok.loss_neg
  have wl : w D.loser = 1 := by dsimp [w]; exact_mod_cast ok.loss_one
  have pos (t : ℝ) (ht : 0 ≤ t) (i : ι) : 0 < x t i := D.coordinate_pos M z i (positive i) ht
  have dL (t : ℝ) (ht : 0 < t) :
      HasDerivAt L (∑ i, w i * D.rate (x t) i) t := by
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.const_mul
    convert (hasDerivAt_pi.mp (M.deriv z t ht) i).log (pos t ht.le i).ne' using 1
    change _ = x t i * _ / x t i
    field_simp [(pos t ht.le i).ne']
    rfl
  have dec (t : ℝ) (ht : 0 < t) : (∑ i, w i * D.rate (x t) i) ≤ b := by
    rw [show (∑ i, w i * D.rate (x t) i) = _ from D.weighted D.loss (x t)]
    apply add_le_of_nonpos_right
    exact Finset.sum_nonpos (fun j _ => mul_nonpos_of_nonpos_of_nonneg
      (by exact_mod_cast ok.loss_slopes j) (pos t ht.le j).le)
  have mono : AntitoneOn (fun t => L t - b*t) (Ici (1:ℝ)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (f' := fun t => (∑ i, w i * D.rate (x t) i) - b*1)
    · intro t ht
      exact ((dL t (zero_lt_one.trans_le ht)).sub ((hasDerivAt_id t).const_mul b)).continuousAt.continuousWithinAt
    · intro t ht
      exact ((dL t (zero_lt_one.trans_le (interior_subset ht))).sub
        ((hasDerivAt_id t).const_mul b)).hasDerivWithinAt
    · intro t ht
      linarith [dec t (zero_lt_one.trans_le (interior_subset ht))]
  obtain ⟨d,hd,keep⟩ := D.target_persists_of_conditions ok M
  let V := fun i => max |Real.log d| |Real.log (D.upper i)|
  let H := ∑ i ∈ D.target, |w i| * V i
  refine ⟨Real.exp (L 1 - b + H),-b,neg_pos.mpr hb,?_⟩
  filter_upwards [keep z (fun i _ => positive i),eventually_ge_atTop (1:ℝ)] with t survive ht
  have lower : -H ≤ ∑ i ∈ D.target, w i * Real.log (x t i) := by
    dsimp [H]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have logs : |Real.log (x t i)| ≤ V i := by
      apply abs_le.mpr
      exact ⟨(neg_le_neg (le_max_left ..)).trans ((neg_abs_le _).trans
        (Real.log_le_log hd (survive i hi))),
        (Real.log_le_log (pos t (zero_le_one.trans ht) i) ((M.flow t z).property.2 i)).trans
          ((le_abs_self _).trans (le_max_right ..))⟩
    exact (abs_le.mp (show |w i * Real.log (x t i)| ≤ _ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left logs (abs_nonneg _))).1
  have step := mono (mem_Ici.mpr (le_refl (1:ℝ))) (mem_Ici.mpr ht) ht
  have split : L t = Real.log (x t D.loser) + ∑ i ∈ D.target, w i * Real.log (x t i) := by
    rw [show Real.log (x t D.loser) = w D.loser * Real.log (x t D.loser) by rw [wl,one_mul]]
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
  rw [← Real.exp_add]
  apply (Real.log_le_iff_le_exp (pos t (zero_le_one.trans ht) _)).mp
  dsimp only at step
  linarith [split,lower]

theorem exponential_loss (ok : D.Valid) (M : Model D.field D.upper) (z : Box D.upper)
    (positive : ∀ i, 0 < z.val i) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ᶠ t : ℝ in atTop, (M.flow t z).val D.loser ≤ C * Real.exp (-(δ*t)) :=
  D.exponential_loss_of_conditions (D.conditions ok) M z positive

end Input
end Maths.LotkaVolterraRelayReduction.CertifiedFace
