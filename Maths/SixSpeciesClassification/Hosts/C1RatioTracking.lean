import Maths.SixSpeciesClassification.Hosts.C1TrackingField
import Maths.SixSpeciesClassification.Hosts.C1PassageBounds

namespace C1Hosts
open Maths.Counterexample Maths.SixSpeciesClassification Set Filter Topology
noncomputable section

private theorem ratio_gap {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℝ, 0 < k ∧ ∀ z : State, (∀ i, 0 < z i) → ∀ θ : ℝ, θ=1 ∨ θ= -1 →
      δ ≤ θ * logRatio z → k*(z 0+z 3) ≤ θ*(z 3-z 0) := by
  let E := Real.exp δ
  have he : 1 < E := Real.one_lt_exp_iff.mpr hδ
  let k := (E-1)/(E+1)
  have den : 0 < E+1 := by linarith
  have id : k*(E+1) = E-1 := div_mul_cancel₀ _ den.ne'
  have helper (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (h : δ ≤ Real.log y-Real.log x) :
      k*(x+y) ≤ y-x := by
    have cmp := Real.exp_le_exp.mpr h
    rw [Real.exp_sub,Real.exp_log hy,Real.exp_log hx] at cmp
    have e : E*x ≤ y := (le_div_iff₀ hx).mp cmp
    apply le_of_mul_le_mul_right (a:=E+1) _ den
    nlinarith only [e,congrArg (fun v : ℝ => v*(x+y)) id]
  refine ⟨k,div_pos (sub_pos.mpr he) den,?_⟩
  intro z pos θ sign h
  rcases sign with rfl|rfl
  · simpa using helper (z 0) (z 3) (pos _) (pos _) (by simpa [logRatio] using h)
  · simp only [neg_one_mul,neg_sub] at h ⊢
    simpa only [add_comm] using helper (z 3) (z 0) (pos _) (pos _) (by simpa [logRatio] using h)

/-- With a synchronized positive initial state, one filling parameter controls
the log ratio for arbitrarily long times spent in the rich region. -/
theorem tracking_strip (H : Interaction) (M m δ : ℝ) (hm : 0 < m) (hδ : 0 < δ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ N : Set State,
      (∀ z ∈ cube M, Rich m z → (∀ i, 0 < z i) → logRatio z = 0 → z ∈ N) ∧
      (∀ z ∈ cube M, Rich m z → (∀ i, 0 < z i) → z ∈ N → |logRatio z| < δ) ∧
      ∀ x : ℝ → State, Solution (matrix H s) (rates H s) x →
        (∀ i, 0 < x 0 i) → x 0 ∈ N → ∀ t ≥ 0,
        (∀ v ∈ Icc 0 t, x v ∈ cube M ∧ Rich m (x v)) → x t ∈ N := by
  obtain ⟨l,J,B,D,hl,hB,hD,field⟩ := tracking_field H M m hm
  obtain ⟨k,hk,gap⟩ := ratio_gap (half_pos hδ)
  have diag : A 0 0 < 0 := by unfold A; exact_mod_cast (node_data true).2.2.2.2
  have low := (show Continuous (fun s : ℝ => s*D) by fun_prop).continuousAt (x:=0) |>.eventually
    (gt_mem_nhds (show 0*D < -(A 0 0*k) by simpa using neg_pos.mpr (mul_neg_of_neg_of_pos diag hk)))
  have small := (show Continuous (fun s : ℝ => 2*s*B) by fun_prop).continuousAt (x:=0) |>.eventually
    (gt_mem_nhds (show 2*0*B < δ/2 by simpa using half_pos hδ))
  filter_upwards [field.filter_mono nhdsWithin_le_nhds,low.filter_mono nhdsWithin_le_nhds,
    small.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0)] with s control low small hs
  change 0 < s at hs
  let N := {z : State | ∀ θ : ℝ, θ=1 ∨ θ= -1 →
    θ*logRatio z - s*tracker H s l J θ z ≤ δ/2+s*B}
  refine ⟨N,?_,?_,?_⟩
  · intro z box rich pos sync θ orient
    rw [sync,mul_zero,zero_sub]
    have a := (abs_le.mp (control z box pos rich θ orient).1).1
    nlinarith only [mul_le_mul_of_nonneg_left a hs.le,hδ]
  · intro z box rich pos inside
    have bound (θ : ℝ) (orient : θ=1 ∨ θ= -1) : θ*logRatio z < δ := by
      have a := (abs_le.mp (control z box pos rich θ orient).1).2
      nlinarith only [inside θ orient,mul_le_mul_of_nonneg_left a hs.le,small]
    exact abs_lt.mpr ⟨by linarith only [bound (-1) (Or.inr rfl)],by linarith only [bound 1 (Or.inl rfl)]⟩
  · intro x sol pos start t ht stay θ orient
    have xp := DissipativeBounds.solution_positive _ _ _ sol pos
    let u := fun v => θ*logRatio (x v) - s*tracker H s l J θ (x v)
    let du := fun v => θ*(perCapita (matrix H s) (rates H s) (x v) 3 -
      perCapita (matrix H s) (rates H s) (x v) 0) - s*trackerRate H s l J θ (x v)
    have info (v) (hv : v ∈ Icc 0 t) := control (x v) (stay v hv).1 (xp v hv.1) (stay v hv).2 θ orient
    have der (v) (hv : v ∈ Icc 0 t) : HasDerivAt u (du v) v := by
      have ld (i) : HasDerivAt (fun w => Real.log (x w i)) (perCapita (matrix H s) (rates H s) (x v) i) v := by
        convert (sol v hv.1 i).log (xp v hv.1 i).ne' using 1
        field_simp [(xp v hv.1 i).ne']
      exact (((ld 3).sub (ld 0)).const_mul θ).sub ((tracker_deriv H s J θ hl sol pos hv.1).const_mul s)
    have sides (v) (hv : v ∈ Icc 0 t) := abs_le.mp (info v hv).1
    apply interval_barrier ht der (start θ orient)
    intro v hv top
    have g := gap (x v) (xp v hv.1) θ orient (by
      dsimp only [u] at top
      linarith only [top,mul_le_mul_of_nonneg_left (sides v hv).1 hs.le])
    have rest := mul_le_mul_of_nonpos_left g diag.le
    have err := mul_le_mul_of_nonneg_left (info v hv).2 hs.le
    have smallD := mul_le_mul_of_nonneg_right low.le (add_nonneg (xp v hv.1 0).le (xp v hv.1 3).le)
    dsimp only [du]
    rw [ratio_rate H s true (x v)]
    nlinarith only [rest,err,smallD]

theorem uniform_ratio_tracking (H : Interaction) (M m δ : ℝ) (hm : 0 < m) (hδ : 0 < δ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x : ℝ → State, Solution (matrix H s) (rates H s) x →
      (∀ i, 0 < x 0 i) → logRatio (x 0) = 0 → ∀ t ≥ 0,
      (∀ v ∈ Icc 0 t, x v ∈ cube M ∧ Rich m (x v)) → |logRatio (x t)| < δ := by
  filter_upwards [tracking_strip H M m δ hm hδ] with s h x sol pos sync t ht stay
  obtain ⟨N,init,thin,inv⟩ := h
  have first := stay 0 ⟨le_rfl,ht⟩
  have last := stay t ⟨ht,le_rfl⟩
  exact thin _ last.1 last.2 (DissipativeBounds.solution_positive _ _ _ sol pos t ht)
    (inv x sol pos (init _ first.1 first.2 pos sync) t ht stay)

end
end C1Hosts
