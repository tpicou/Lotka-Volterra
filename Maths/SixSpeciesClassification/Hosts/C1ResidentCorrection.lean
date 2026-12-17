import Maths.SixSpeciesClassification.Hosts.C1Gate

namespace C1Hosts
open Maths.Counterexample Maths.SixSpeciesClassification Set Filter Topology MeasureTheory
noncomputable section

/-- A bounded replacement on compact boxes for the logarithm of a resident
density. Its derivative agrees with the logarithmic derivative above the cutoff. -/
def cutLog (l u : ℝ) := ∫ v in l..u, (max l v)⁻¹

private theorem cutLog_deriv {l : ℝ} (hl : 0 < l) (u : ℝ) :
    HasDerivAt (cutLog l) (max l u)⁻¹ u := by
  have c : Continuous (fun v : ℝ => (max l v)⁻¹) :=
    (continuous_const.max continuous_id).inv₀ (fun v => (hl.trans_le (le_max_left l v)).ne')
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

def chartLog (H : Interaction) (b : Bool) (s l : ℝ) (x : State) :=
  ∑ k, weightsAt H b s k * cutLog l (x (resident b k))

def chartRate (H : Interaction) (b : Bool) (s l : ℝ) (x : State) :=
  ∑ k, weightsAt H b s k * ((max l (x (resident b k)))⁻¹ *
    (x (resident b k) * perCapita (matrix H s) (rates H s) x (resident b k)))

theorem chart_deriv (H : Interaction) (b : Bool) (s : ℝ) {l : ℝ} (hl : 0 < l)
    {x : ℝ → State} (sol : Solution (matrix H s) (rates H s) x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun v => chartLog H b s l (x v)) (chartRate H b s l (x t)) t := by
  apply HasDerivAt.fun_sum
  intro k _
  exact ((cutLog_deriv hl _).comp t (sol t ht (resident b k))).const_mul _

private theorem wc (H : Interaction) (b : Bool) (z : State) (k : Fin 3) :
    ContinuousAt (fun v : ℝ × State => weightsAt H b v.1 k) (0,z) :=
  ((continuous_apply k).continuousAt.comp (weights_continuous H b)).tendsto.comp
    (show Tendsto (Prod.fst : ℝ × State → ℝ) (𝓝 ((0:ℝ),z)) (𝓝 0) from continuous_fst.continuousAt)

private theorem chartLog_cont (H : Interaction) (b : Bool) {l : ℝ} (hl : 0 < l) (z : State) :
    ContinuousAt (fun v : ℝ × State => chartLog H b v.1 l v.2) (0,z) := by
  apply tendsto_finsetSum
  intro k _
  exact (wc H b z k).mul ((cutLog_deriv hl _).continuousAt.comp
    (((continuous_apply (resident b k)).comp continuous_snd).continuousAt))

private theorem chartRate_cont (H : Interaction) (b : Bool) {l : ℝ} (hl : 0 < l) (z : State) :
    ContinuousAt (fun v : ℝ × State => chartRate H b v.1 l v.2) (0,z) := by
  apply tendsto_finsetSum
  intro k _
  apply (wc H b z k).mul
  have field : Continuous (fun v : ℝ × State => perCapita (matrix H v.1) (rates H v.1) v.2 (resident b k)) := by
    unfold perCapita matrix rates; fun_prop
  have xc := (continuous_apply (resident b k)).comp (continuous_snd (X:=ℝ) (Y:=State))
  exact (((continuous_const.max xc).inv₀ (fun v => (hl.trans_le (le_max_left l _)).ne')).mul
    (xc.mul field)).continuousAt

theorem common_residual (H : Interaction) (b : Bool) (x : State) :
    residual H true x = residual H b x := by
  linarith only [ratio_rate H 1 true x, ratio_rate H 1 b x]

def omitted (b : Bool) : Fin 6 := if b then 2 else 4

/-- Away from a resident face the only errors are the two clone densities
and the one omitted exterior density. All bounds are uniform near zero. -/
theorem chart_controls (H : Interaction) (b : Bool) (l M : ℝ) (hl : 0 < l) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝 (0:ℝ), ∀ z ∈ cube M,
      |chartLog H b s l z| ≤ C ∧ |residual H true z - chartRate H b s l z| ≤ C ∧
      ((∀ k, l ≤ z (resident b k)) →
        |residual H true z - chartRate H b s l z| ≤ C*(z 0+z 3+z (omitted b))) := by
  have cM : IsCompact (cube M) := isCompact_Icc
  obtain ⟨L,hL,bcL⟩ := uniform_bound cM (chartLog_cont H b hl)
  have rc : Continuous (fun v : ℝ × State => residual H true v.2) := by unfold residual; fun_prop
  obtain ⟨R,hR,bcR⟩ := uniform_bound cM (fun z => rc.continuousAt.sub (chartRate_cont H b hl z))
  let C := fun s => ∑ j, |coefficientsAt H b s j|
  have cc : ContinuousAt C 0 := by
    apply tendsto_finsetSum
    intro j _
    exact (coefficients_continuous H b j).abs
  have c0 : 0 ≤ C 0 := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  let B := L+R+C 0+1
  have near := cc.eventually (gt_mem_nhds (show C 0 < B by dsimp [B]; linarith))
  refine ⟨B,by dsimp [B]; linarith,?_⟩
  filter_upwards [bcL,bcR,near,resident_decomposition H b] with s capL capR small dec z hz
  refine ⟨(capL z hz).trans (by dsimp [B]; linarith),(capR z hz).trans (by dsimp [B]; linarith),?_⟩
  intro hr
  have deriv : chartRate H b s l z = ∑ k, weightsAt H b s k * perCapita (matrix H s) (rates H s) z (resident b k) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [max_eq_right (hr k)]
    field_simp [(hl.trans_le (hr k)).ne']
  rw [common_residual H b,dec.2 z,deriv,add_sub_cancel_left]
  let D := z 0 + z 3 + z (omitted b)
  have pos (j) : 0 ≤ z j := hz.1 j
  have nonneg : 0 ≤ D := add_nonneg (add_nonneg (pos 0) (pos 3)) (pos _)
  calc
    |∑ j, coefficientsAt H b s j*z j| ≤ ∑ j, |coefficientsAt H b s j*z j| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ j, |coefficientsAt H b s j| * D := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul,abs_of_nonneg (pos j)]
      by_cases resident' : present b j
      · obtain ⟨k,rfl⟩ := resident'
        simp [dec.1 k]
      · have hj : j=0 ∨ j=3 ∨ j=omitted b := by
          revert resident'
          cases b <;> fin_cases j <;> decide
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        rcases hj with h|h|h <;> rw [h] <;> dsimp only [D] <;> linarith [pos 0,pos 3,pos (omitted b)]
    _ = C s * D := (Finset.sum_mul ..).symm
    _ ≤ B * D := mul_le_mul_of_nonneg_right small.le nonneg

end
end C1Hosts
