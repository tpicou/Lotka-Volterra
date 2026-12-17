import Maths.SixSpeciesClassification.Hosts.C1Flight

namespace C1Hosts
open Maths.Counterexample Maths.SixSpeciesClassification Set Filter Topology
noncomputable section

def cube (M : ℝ) : Set State := Icc 0 (fun _ => M)

theorem compact_upper {X : Type*} [TopologicalSpace X] {S : Set X} (cS : IsCompact S)
    {f : X → ℝ} (cont : ContinuousOn f S) : ∃ K : ℝ, 0 < K ∧ ∀ x ∈ S, |f x| ≤ K := by
  by_cases h : S.Nonempty
  · obtain ⟨a,ha,top⟩ := cS.exists_isMaxOn h cont.abs
    exact ⟨|f a|+1,by positivity,fun x hx => (top hx).trans (by linarith)⟩
  · exact ⟨1,zero_lt_one,fun x hx => (h ⟨x,hx⟩).elim⟩

theorem compact_lower {X : Type*} [TopologicalSpace X] {S : Set X} (cS : IsCompact S)
    {f : X → ℝ} (cont : ContinuousOn f S) (pos : ∀ x ∈ S, 0 < f x) :
    ∃ η : ℝ, 0 < η ∧ ∀ x ∈ S, η ≤ f x := by
  by_cases h : S.Nonempty
  · obtain ⟨a,ha,bot⟩ := cS.exists_isMinOn h cont
    exact ⟨f a,pos a ha,fun _ hx => bot hx⟩
  · exact ⟨1,zero_lt_one,fun x hx => (h ⟨x,hx⟩).elim⟩

theorem uniform_bound {X : Type*} [TopologicalSpace X] {S : Set X} (cS : IsCompact S)
    {f : ℝ × X → ℝ} (cont : ∀ x, ContinuousAt f (0,x)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ s in 𝓝 (0:ℝ), ∀ x ∈ S, |f (s,x)| ≤ K := by
  obtain ⟨C,hC,cap⟩ := compact_upper cS (f:=fun x => f (0,x))
    (fun x _ => ((cont x).comp (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt)
  let U := {p : ℝ × X | |f p| < C+1}
  refine ⟨C+1,by positivity,?_⟩
  have h := PerturbedBox.uniform_open (p:=(0:ℝ)) cS (isOpen_interior (s:=U)) (by
    intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    exact (cont x).abs.eventually (gt_mem_nhds ((cap x hx).trans_lt (by linarith))))
  filter_upwards [h] with s hs x hx using (show |f (s,x)| < C+1 from interior_subset (s:=U) (hs x hx)).le

private abbrev a : ℝ := weightQ 2
private abbrev b : ℝ := -(weightQ 4 : ℝ)
private abbrev c : ℝ := -(weightQ 1 : ℝ)
private abbrev d : ℝ := -(weightQ 5 : ℝ)

private theorem exponents : 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ 0 < c ∧ 0 < d := by
  obtain ⟨_,_,hc,hd,ha,la,hb,lb⟩ := weight_bounds
  dsimp [a,b,c,d]
  exact_mod_cast (show 0 < weightQ 2 ∧ weightQ 2 < 1 ∧ 0 < -weightQ 4 ∧
    -weightQ 4 < 1 ∧ 0 < -weightQ 1 ∧ 0 < -weightQ 5 from
    ⟨ha,la,neg_pos.mpr hb,lb,neg_pos.mpr hc,neg_pos.mpr hd⟩)

private def leftMass (z : State) := (z 2)^a
private def commonMass (z : State) := (z 1)^c * (z 5)^d
private def rightMass (z : State) := (z 4)^b * commonMass z

def share (z : State) := Real.exp (phase z) / (1 + Real.exp (phase z))

theorem share_range (z : State) : 0 < share z ∧ share z < 1 := by
  have e := Real.exp_pos (phase z)
  refine ⟨div_pos e (by linarith),?_⟩
  exact (div_lt_one (by linarith)).mpr (by linarith)

private theorem masses (z : State) (hz : ∀ i, 0 < z i) :
    leftMass z = share z * (leftMass z + rightMass z) ∧
    rightMass z = (1-share z) * (leftMass z + rightMass z) := by
  have expansion : phase z = Real.log (z 2)*a -
      (Real.log (z 4)*b + (Real.log (z 1)*c + Real.log (z 5)*d)) := by
    simp [phase,Fin.sum_univ_succ,weight_bounds.1,weight_bounds.2.1,a,b,c,d]
    ring
  have rat : Real.exp (phase z) = leftMass z / rightMass z := by
    rw [expansion,Real.exp_sub,Real.exp_add,Real.exp_add]
    simp [leftMass,rightMass,commonMass,Real.rpow_def_of_pos,hz]
  have l : 0 < leftMass z := Real.rpow_pos_of_pos (hz _) _
  have r : 0 < rightMass z := mul_pos (Real.rpow_pos_of_pos (hz 4) _) (mul_pos (Real.rpow_pos_of_pos (hz 1) _) (Real.rpow_pos_of_pos (hz 5) _))
  have rs : rightMass z + leftMass z ≠ 0 := (add_pos r l).ne'
  simp only [share,rat]
  constructor <;> field_simp <;> ring

theorem share_deriv (H : Interaction) (s : ℝ) {x : ℝ → State} (sol : Solution (matrix H s) (rates H s) x)
    (pos : ∀ i, 0 < x 0 i) {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (fun v => share (x v))
      (share (x t)*(1-share (x t))*speed H s (x t)) t := by
  have e := (phase_derivative H s x sol pos ht).exp
  have n : 1 + Real.exp (phase (x t)) ≠ 0 := by positivity
  convert e.div (e.const_add 1) n using 1 <;> first | rfl | (unfold share; field_simp)

/-- Along the clone-free part of the rich region, the phase selects a resident
triple bounded away from zero. The missing exterior abundance is bounded by
the fraction assigned to the other triple. -/
theorem share_charts (M m : ℝ) (hm : 0 < m) :
    ∃ l K : ℝ, 0 < l ∧ 0 < K ∧ ∀ z ∈ cube M, (∀ i, 0 < z i) →
      m ≤ z 1 → m ≤ z 5 → m ≤ z 2 + z 4 →
      (share z ≤ 1/2 → (∀ k, l ≤ z (resident true k)) ∧ z 2 ≤ K*share z) ∧
      (1/2 ≤ share z → (∀ k, l ≤ z (resident false k)) ∧ z 4 ≤ K*(1-share z)) := by
  obtain ⟨ha,la,hb,lb,hc,hd⟩ := exponents
  have contL : Continuous leftMass := (continuous_apply 2).rpow_const (fun _ => Or.inr ha.le)
  have contC : Continuous commonMass := ((continuous_apply 1).rpow_const (fun _ => Or.inr hc.le)).mul
    ((continuous_apply 5).rpow_const (fun _ => Or.inr hd.le))
  have contR : Continuous rightMass := ((continuous_apply 4).rpow_const (fun _ => Or.inr hb.le)).mul contC
  let S := cube M ∩ {z : State | m ≤ z 1} ∩ {z : State | m ≤ z 5} ∩ {z : State | m ≤ z 2 + z 4}
  have cs : IsCompact S := ((isCompact_Icc.inter_right (isClosed_le continuous_const (continuous_apply 1))).inter_right
    (isClosed_le continuous_const (continuous_apply 5))).inter_right
    (isClosed_le continuous_const ((continuous_apply 2).add (continuous_apply 4)))
  have cp (z) (hz : z ∈ S) : 0 < commonMass z := mul_pos (Real.rpow_pos_of_pos (hm.trans_le hz.1.1.2) _)
    (Real.rpow_pos_of_pos (hm.trans_le hz.1.2) _)
  obtain ⟨l4,hl4,cap4⟩ := compact_lower (cs.inter_right (isClosed_le contL contR)) (continuous_apply 4).continuousOn (by
    intro z h
    by_contra! bad
    have eq : z 4 = 0 := le_antisymm bad (h.1.1.1.1.1 4)
    have pos : 0 < z 2 := by have s : m ≤ z 2 + z 4 := h.1.2; linarith
    have le : leftMass z ≤ rightMass z := h.2
    have : rightMass z = 0 := by simp [rightMass,eq,Real.zero_rpow hb.ne']
    exact (Real.rpow_pos_of_pos pos a).not_ge (le.trans_eq this))
  obtain ⟨l2,hl2,cap2⟩ := compact_lower (cs.inter_right (isClosed_le contR contL)) (continuous_apply 2).continuousOn (by
    intro z h
    by_contra! bad
    have eq : z 2 = 0 := le_antisymm bad (h.1.1.1.1.1 2)
    have pos : 0 < z 4 := by have s : m ≤ z 2 + z 4 := h.1.2; linarith
    have le : rightMass z ≤ leftMass z := h.2
    have : leftMass z = 0 := by simp [leftMass,eq,Real.zero_rpow ha.ne']
    exact (mul_pos (Real.rpow_pos_of_pos pos b) (cp z h.1)).not_ge (le.trans_eq this))
  obtain ⟨k1,hk1,cap1⟩ := compact_upper cs
    ((((continuous_apply 2).rpow_const (fun _ => Or.inr (sub_nonneg.mpr la.le))).mul (contL.add contR)).continuousOn)
  obtain ⟨k2,hk2,capB⟩ := compact_upper cs
    (((((continuous_apply 4).rpow_const (fun _ => Or.inr (sub_nonneg.mpr lb.le))).mul (contL.add contR)).continuousOn).div
      contC.continuousOn (fun z hz => (cp z hz).ne'))
  let l := min m (min l2 l4)
  refine ⟨l,max k1 k2,lt_min hm (lt_min hl2 hl4),hk1.trans_le (le_max_left ..),?_⟩
  intro z box pos c1 c5 pair
  have mem : z ∈ S := ⟨⟨⟨box,c1⟩,c5⟩,pair⟩
  have ma := masses z pos
  have p := share_range z
  have total : 0 < leftMass z + rightMass z := add_pos (Real.rpow_pos_of_pos (pos 2) _) (mul_pos (Real.rpow_pos_of_pos (pos 4) _) (cp z mem))
  have lm : l ≤ m := min_le_left ..
  constructor
  · intro half
    have order : leftMass z ≤ rightMass z := ma.1.trans_le ((mul_le_mul_of_nonneg_right (by linarith : share z ≤ 1-share z) total.le).trans_eq ma.2.symm)
    refine ⟨?_,?_⟩
    · intro k
      fin_cases k
      · exact lm.trans c1
      · exact ((min_le_right m _).trans (min_le_right l2 l4)).trans (cap4 z ⟨mem,order⟩)
      · exact lm.trans c5
    · have fac : z 2 = (z 2)^(1-a) * leftMass z := by
        rw [leftMass,← Real.rpow_add (pos _), sub_add_cancel,Real.rpow_one]
      calc
        z 2 = ((z 2)^(1-a)*(leftMass z+rightMass z)) * share z := by
          conv_lhs => rw [fac,ma.1]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (((le_abs_self _).trans (cap1 z mem)).trans (le_max_left ..)) p.1.le
  · intro half
    have order : rightMass z ≤ leftMass z := ma.2.trans_le ((mul_le_mul_of_nonneg_right (by linarith : 1-share z ≤ share z) total.le).trans_eq ma.1.symm)
    refine ⟨?_,?_⟩
    · intro k
      fin_cases k
      · exact lm.trans c1
      · exact ((min_le_right m _).trans (min_le_left l2 l4)).trans (cap2 z ⟨mem,order⟩)
      · exact lm.trans c5
    · have fac : z 4 * commonMass z = (z 4)^(1-b) * rightMass z := by
        rw [rightMass,← mul_assoc,← Real.rpow_add (pos _),sub_add_cancel,Real.rpow_one]
      have eq : z 4 = (((z 4)^(1-b)*(leftMass z+rightMass z))/commonMass z) * (1-share z) := by
        field_simp [(cp z mem).ne']
        conv_lhs => rw [fac,ma.2]
        ring
      apply eq.trans_le
      exact mul_le_mul_of_nonneg_right (((le_abs_self _).trans (capB z mem)).trans (le_max_right ..)) (sub_nonneg.mpr p.2.le)

end
end C1Hosts
