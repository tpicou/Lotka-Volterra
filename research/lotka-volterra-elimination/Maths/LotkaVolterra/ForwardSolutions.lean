import Maths.LotkaVolterra.Permanence
import Maths.SixSpeciesClassification.TerminalTrap
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace Maths.LotkaVolterra
open Set Filter Topology
variable {I : Type*} [Fintype I] {A : I → I → ℝ} {r : I → ℝ}

theorem solution_positive {x : ℝ → I → ℝ} (hx : Solution A r x)
    (hp : ∀ i, 0 < x 0 i) {t : ℝ} (ht : 0 ≤ t) (i : I) : 0 < x t i := by
  let y := fun s : ℝ => x (max s 0)
  have xc : ContinuousOn x (Ici 0) := fun s hs =>
    (hasDerivAt_pi.mpr (hx s hs)).continuousAt.continuousWithinAt
  have yc : Continuous y := xc.comp_continuous (continuous_id.max continuous_const)
    (fun s => show 0 ≤ max s 0 from le_max_right s 0)
  have gc : Continuous (fun s => growth A r (y s) i) := by
    unfold growth
    fun_prop
  have E := SixSpeciesClassification.TerminalTrap.coordinate_evolution
    (fun s => y s i) (fun s => growth A r (y s) i) ((continuous_apply i).comp yc) gc ht (by
      intro s hs
      have same : (fun u => y u i) =ᶠ[𝓝 s] (fun u => x u i) := by
        filter_upwards [eventually_gt_nhds hs.1] with u hu using by simp [y,max_eq_left hu.le]
      simpa only [y,max_eq_left hs.1.le] using (hx s hs.1.le i).congr_of_eventuallyEq same)
  simp only [y,max_eq_left ht,max_self] at E
  rw [E]
  exact mul_pos (hp i) (Real.exp_pos _)

/-- A classical half-line solution can be extended to negative times with
its initial tangent. All nonnegative values, including the initial state,
are preserved. This identifies the two endpoint derivative conventions. -/
theorem extend_forward {x : ℝ → I → ℝ} (hc : ContinuousOn x (Ici 0))
    (hd : ∀ t > 0, ∀ i, HasDerivAt (fun s => x s i) (x t i * growth A r (x t) i) t) :
    ∃ y, Solution A r y ∧ ∀ t ≥ 0, y t = x t := by
  let f := fun z : I → ℝ => fun i => z i * growth A r z i
  let y := fun t : ℝ => if 0 ≤ t then x t else fun i => x 0 i + t * f (x 0) i
  have eq (t : ℝ) (h : 0 ≤ t) : y t = x t := by simp [y, h]
  refine ⟨y, ?_, eq⟩
  intro t ht i
  rw [eq t ht]
  rcases ht.eq_or_lt with h | h
  · subst t
    have ci := (continuous_apply i).continuousOn.comp hc (mapsTo_univ _ _)
    have cf : Continuous (fun z => f z i) := by dsimp [f,growth]; fun_prop
    have lim : Tendsto (fun t => deriv (fun s => x s i) t) (𝓝[>] 0) (𝓝 (f (x 0) i)) := by
      have base := cf.continuousAt.tendsto.comp ((hc 0 (by simp)).mono Ioi_subset_Ici_self)
      apply base.congr'
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s) using (hd s hs i).deriv.symm
    have right := hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi (0:ℝ))
      (fun t ht => (hd t ht i).differentiableAt.differentiableWithinAt)
      ((ci 0 (by simp)).mono Ioi_subset_Ici_self) self_mem_nhdsWithin lim
    have R : HasDerivWithinAt (fun s => y s i) (f (x 0) i) (Ici 0) 0 :=
      right.congr (fun t ht => congrFun (eq t ht) i) (congrFun (eq 0 le_rfl) i)
    have L : HasDerivWithinAt (fun s => y s i) (f (x 0) i) (Iic 0) 0 := by
      have lin : HasDerivAt (fun t : ℝ => x 0 i + t * f (x 0) i) (f (x 0) i) 0 := by
        simpa using (((hasDerivAt_id (0:ℝ)).mul_const (f (x 0) i)).const_add (x 0 i))
      apply lin.hasDerivWithinAt.congr
      · intro s hs
        rcases (show s ≤ 0 from hs).eq_or_lt with e | neg
        · simp [e,y]
        · simp [y,not_le.mpr neg]
      · simp [y]
    have both := L.union R
    rwa [Iic_union_Ici,hasDerivWithinAt_univ] at both
  · apply (hd t h i).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds h] with s hs using congrFun (eq s hs.le) i

/-- Finitely many positive coordinate bounds give one uniform scalar box,
including when the species type is empty. -/
theorem common_box {I : Type*} [Fintype I] (lo hi : I → ℝ) (pos : ∀ i, 0 < lo i) :
    ∃ l u : ℝ, 0 < l ∧ l < u ∧ ∀ i, l ≤ lo i ∧ hi i ≤ u := by
  classical
  suffices h : ∀ s : Finset I, ∃ l u : ℝ, 0 < l ∧ l < u ∧
      ∀ i ∈ s, l ≤ lo i ∧ hi i ≤ u by simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,2,by norm_num,by norm_num,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨l,u,hl,hu,h⟩ := ih
    refine ⟨min l (lo i),max u (hi i),lt_min hl (pos i),
      (min_le_left ..).trans_lt (hu.trans_le (le_max_left ..)),?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | mem
    · exact ⟨min_le_right ..,le_max_right ..⟩
    · exact ⟨(min_le_left ..).trans (h _ mem).1,(h _ mem).2.trans (le_max_left ..)⟩

end Maths.LotkaVolterra
