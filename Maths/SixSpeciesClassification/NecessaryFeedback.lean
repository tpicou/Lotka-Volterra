import Maths.SixSpeciesClassification.Classification

/-! Necessary conditions on the interaction signs. A singular realization
has an affine line of equilibria, allowing positive constant trajectories
arbitrarily close to the boundary for the same growth vector. -/
namespace Maths.SixSpeciesClassification
open Maths.Counterexample Filter

/-- Every sign realization of a qualitatively permanent pattern has
trivial kernel. The growth vector is chosen after the realization. -/
theorem kernel_trivial_of_qualitative {A B : Interaction} (hp : QualitativelyPermanent A)
    (signs : SameSigns B A) (u : State) (ker : ∀ i, (∑ j, B i j * u j) = 0) : u = 0 := by
  classical
  by_contra nz
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  let w := fun j => u j / u i
  have wi : w i = 1 := div_self hi
  let b := fun j => if j = i then (0 : ℝ) else 1 + |w j|
  let y (t : ℝ) := fun j => b j + t*w j
  let r := fun k => -(∑ j, B k j * b j)
  have resident (t : ℝ) (k) : perCapita B r (y t) k = 0 := by
    have eq (j) : B k j * (b j + t*w j) = B k j*b j + (t/u i)*(B k j * u j) := by
      dsimp [w]
      ring
    simp only [perCapita,r,y,eq,Finset.sum_add_distrib,← Finset.mul_sum,ker,mul_zero]
    ring
  have positive {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (j) : 0 < y t j := by
    by_cases h : j = i
    · subst j; simpa [y,b,wi] using ht
    · have bound : -(t*w j) ≤ |w j| := by
        calc -(t*w j) ≤ |t*w j| := neg_le_abs _
             _ = t*|w j| := by rw [abs_mul,abs_of_pos ht]
             _ ≤ |w j| := by simpa using mul_le_mul_of_nonneg_right ht' (abs_nonneg (w j))
      simp only [y,b,ite_eq_right h]
      linarith
  obtain ⟨lo,hi',hlo,_,box⟩ := (permanent_iff_eventual_box B r).mp
    (hp B signs r ⟨y 1,positive zero_lt_one le_rfl,resident 1⟩)
  let t := min (lo/2) 1
  have hpos : 0 < t := lt_min (half_pos hlo) zero_lt_one
  have solution : Solution B r (fun _ => y t) := by
    intro time _ j
    simpa [resident] using (hasDerivAt_const time (y t j))
  obtain ⟨_,box'⟩ := (box (fun _ => y t) (positive hpos (min_le_right _ _)) solution).exists
  have small : lo ≤ t := by simpa [y,b,wi] using (box' i).1
  exact (not_le_of_gt (half_lt_self hlo)) (small.trans (min_le_left _ _))

/-- Every vertex in the nonempty selected set has an incoming signed edge
that agrees with the product of its two vertex labels. -/
def AlignedFeedback (A : Interaction) (S : Finset (Fin 6)) (v : State) : Prop :=
  ∀ i ∈ S, ∃ j ∈ S, j ≠ i ∧ 0 < A i j * v i * v j

private theorem feedback_row {A : Interaction} (hn : ∀ i, A i i < 0) (v : State)
    (i q : Fin 6) (ne : q ≠ i) (pos : 0 < A i q * v i * v q) :
    ∃ row : State, (∀ j, (row j < 0 ↔ A i j < 0) ∧ (0 < row j ↔ 0 < A i j)) ∧
      (∑ j, row j * v j) = 0 := by
  classical
  let others := Finset.univ.erase i
  let L := ∑ j ∈ others.erase q, A i j * v j
  let c := (|v i * L| + 1) / (A i q * v i * v q)
  have hc : 0 < c := div_pos (by positivity) pos
  let off := fun j => if j = q then c * A i j else A i j
  let sum := ∑ j ∈ others, off j * v j
  have sum_eq : sum = L + c * A i q * v q := by
    have hq : q ∈ others := Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩
    change (∑ j ∈ others, off j * v j) = _
    rw [← Finset.sum_erase_add _ _ hq]
    simp only [off,ite_eq_left rfl]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    simp [(Finset.mem_erase.mp hj).1]
  have large : 0 < v i * sum := by
    have h := div_mul_cancel₀ (|v i * L|+1) pos.ne'
    change c * (A i q * v i * v q) = _ at h
    rw [sum_eq]
    nlinarith [neg_abs_le (v i * L)]
  have nz : v i ≠ 0 := by intro h; simp [h] at large
  have dneg : -sum / v i < 0 := by
    rcases lt_or_gt_of_ne nz with h | h
    · exact div_neg_of_pos_of_neg (neg_pos.mpr (neg_of_mul_pos_right large h.le)) h
    · exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (pos_of_mul_pos_right large h.le)) h
  let row j := if j = i then -sum / v i else off j
  refine ⟨row,fun j => ?_,?_⟩
  · by_cases h : j = i
    · subst j; simp [row,dneg,(hn i),dneg.not_gt,(hn i).not_gt]
    · by_cases eq : j = q
      · subst j
        simp [row,h,off,hc]
        simpa using (mul_lt_mul_iff_right₀ hc : c * A i q < c * 0 ↔ A i q < 0)
      · simp [row,h,off,eq]
  · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have rest : (∑ j ∈ Finset.univ.erase i, row j * v j) = sum := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [row,(Finset.mem_erase.mp hj).1]
    rw [rest]
    simp [row,div_mul_cancel₀ _ nz]

/-- Any nonempty aligned signed cycle, including one contained in an
arbitrary larger signed host, precludes qualitative permanence. The host
may have unbalanced extra interactions incident to the cycle. -/
theorem not_permanent_of_aligned_feedback {A : Interaction} (hn : ∀ i, A i i < 0)
    {T : Finset (Fin 6)} (ht : T.Nonempty) {v : State} (seed : AlignedFeedback A T v) :
    ¬ QualitativelyPermanent A := by
  classical
  let family := Finset.univ.filter (fun S : Finset (Fin 6) => S.Nonempty ∧ ∃ u, AlignedFeedback A S u)
  have mem : T ∈ family := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht,v,seed⟩
  obtain ⟨S,hS,largest⟩ := Finset.exists_max_image family Finset.card ⟨T,mem⟩
  obtain ⟨inh,u,good⟩ := (Finset.mem_filter.mp hS).2
  have nz (i) (hi : i ∈ S) : u i ≠ 0 := by
    obtain ⟨j,_,_,pos⟩ := good i hi
    intro zero
    simp [zero] at pos
  have closed (i) (hi : i ∉ S) (j) (hj : j ∈ S) : A i j = 0 := by
    by_contra edge
    have ij : j ≠ i := fun eq => hi (eq ▸ hj)
    let w := Function.update u i (A i j * u j)
    have ext : AlignedFeedback A (insert i S) w := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · refine ⟨j,Finset.mem_insert_of_mem hj,ij,?_⟩
        simp only [w,Function.update_self,Function.update_of_ne ij]
        nlinarith [sq_pos_of_ne_zero (mul_ne_zero edge (nz j hj))]
      · obtain ⟨l,hl,lk,pos⟩ := good k hk
        have ki : k ≠ i := fun eq => hi (eq ▸ hk)
        have li : l ≠ i := fun eq => hi (eq ▸ hl)
        exact ⟨l,Finset.mem_insert_of_mem hl,lk,by simpa [w,ki,li] using pos⟩
    have upper := largest (insert i S) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,Finset.insert_nonempty _ _,w,ext⟩)
    simp [Finset.card_insert_of_notMem hi] at upper
  let w := fun i => if i ∈ S then u i else 0
  have rows (i) : ∃ row : State,
      (∀ j, (row j < 0 ↔ A i j < 0) ∧ (0 < row j ↔ 0 < A i j)) ∧ (∑ j, row j * w j) = 0 := by
    by_cases hi : i ∈ S
    · obtain ⟨j,hj,ne,pos⟩ := good i hi
      exact feedback_row hn w i j ne (by simpa [w,hi,hj] using pos)
    · refine ⟨A i,fun _ => ⟨Iff.rfl,Iff.rfl⟩,Finset.sum_eq_zero (fun j _ => ?_)⟩
      by_cases hj : j ∈ S
      · simp [closed i hi j hj]
      · simp [w,hj]
  choose B spec using rows
  intro perm
  have zero := kernel_trivial_of_qualitative perm (fun i => (spec i).1) w (fun i => (spec i).2)
  obtain ⟨i,hi⟩ := inh
  have h := congrFun zero i
  exact nz i hi (by simpa [w,hi] using h)

/-- HKS condition (C1) for all simple cycles of a six-species host. A zero
edge makes the product zero. This covers every even number of negative
edges, including an all-positive cycle. -/
theorem cycle_product_nonpos_of_qualitative {A : Interaction} (hn : ∀ i, A i i < 0)
    (hp : QualitativelyPermanent A) {d : ℕ} (v : Fin (d+1) ↪ Fin 6)
    (distinct : ∀ i, v i ≠ v (finRotate _ i)) :
    (∏ i, A (v (finRotate _ i)) (v i)) ≤ 0 := by
  classical
  by_contra! positive
  let a := fun i => A (v (finRotate _ i)) (v i)
  let edge (k : ℕ) := if h : k < d+1 then a ⟨k,h⟩ else 1
  have atIndex (i : Fin (d+1)) : edge i = a i := by simp only [edge,dite_eq_left i.isLt]
  let partialProduct (k : ℕ) := ∏ j ∈ Finset.range k, edge j
  have total : 0 < partialProduct (d+1) := by
    rw [show partialProduct (d+1) = ∏ i : Fin (d+1), edge i from (Fin.prod_univ_eq_prod_range _ _).symm]
    simpa only [atIndex] using positive
  have nonzero (k) (hk : k < d+1) : edge k ≠ 0 := by
    intro h
    exact total.ne' (Finset.prod_eq_zero (Finset.mem_range.mpr hk) h)
  let label : State := Function.extend v (fun i => partialProduct i.val) (fun _ => 0)
  have lab (i : Fin (d+1)) : label (v i) = partialProduct i.val := v.injective.extend_apply _ _ _
  have aligned (i : Fin (d+1)) : 0 < a i * label (v (finRotate _ i)) * label (v i) := by
    rw [lab,lab,coe_finRotate]
    split_ifs with last
    · subst i
      change 0 < a (Fin.last d) * partialProduct 0 * partialProduct d
      have h : partialProduct (d+1) = partialProduct d * a (Fin.last d) := by
        rw [show partialProduct (d+1) = partialProduct d * edge d from Finset.prod_range_succ ..]
        rw [show edge d = a (Fin.last d) from atIndex (Fin.last d)]
      simpa [partialProduct, h, mul_comm] using total
    · have pre : partialProduct i.val ≠ 0 := Finset.prod_ne_zero_iff.mpr
          (fun j hj => nonzero j ((Finset.mem_range.mp hj).trans i.isLt))
      have step : partialProduct (i.val+1) = partialProduct i.val * a i := by
        rw [show partialProduct (i.val+1) = partialProduct i.val * edge i from Finset.prod_range_succ ..,atIndex]
      rw [step]
      have ha : a i ≠ 0 := atIndex i ▸ nonzero i.val i.isLt
      nlinarith [sq_pos_of_ne_zero (mul_ne_zero ha pre)]
  let S := Finset.univ.image v
  have hs : S.Nonempty := Finset.univ_nonempty.image v
  apply not_permanent_of_aligned_feedback hn hs (v := label) _ hp
  intro k hk
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
  let prev := (finRotate (d+1)).symm i
  have step : finRotate (d+1) prev = i := (finRotate _).apply_symm_apply _
  exact ⟨v prev,Finset.mem_image_of_mem _ (Finset.mem_univ _),
    by simpa only [step] using distinct prev,by simpa only [a,step] using aligned prev⟩

end Maths.SixSpeciesClassification
