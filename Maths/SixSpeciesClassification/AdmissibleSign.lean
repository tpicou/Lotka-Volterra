import Maths.SixSpeciesClassification.AdmissibleFlow

/-! The cycle condition implies the P-matrix sign property of the negative
interaction matrix. This form also applies to a vector supported on any
principal set. -/
namespace Maths.SixSpeciesClassification
open Maths.Counterexample RelayChain.Obstructions

/-- Along a simple cycle the unique negative coefficient precludes strict
positivity of every coefficient multiplied by its two endpoint values. -/
private theorem no_signed_walk {A : Interaction} (hn : ∀ i, A i i < 0)
    (ha : Admissible (graph A hn)) (u : State) (x : ℕ → Fin 6)
    (walk : ∀ k < 6, let i := x (k+1); let j := x k
      i ≠ j ∧ 0 < A i j * u i * u j) : False := by
  classical
  obtain ⟨d,v,steps⟩ := cycle_of_six_steps (fun i j => i ≠ j ∧ 0 < A i j * u i * u j) x walk
  let p := finRotate (d+1)
  let a := fun i => A (v (p i)) (v i)
  have nz (i) : a i ≠ 0 := by
    intro h
    have hpos := (steps i).2
    change 0 < a i * _ * _ at hpos
    simp [h] at hpos
  have orbit (i j) : ∃ n : ℕ, p^[n] i = j := by
    refine ⟨(j-i).val, ?_⟩
    rw [← finCycle_eq_finRotate_iterate, finCycle_apply]
    abel
  obtain ⟨i,neg,unique⟩ := ha v p orbit (fun j => ⟨(steps j).1.symm,nz j⟩)
  have prodneg : (∏ j, a j) < 0 := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    apply mul_neg_of_pos_of_neg _ neg
    apply Finset.prod_pos
    intro j hj
    rcases lt_or_gt_of_ne (nz j) with bad | pos
    · exact (Finset.mem_erase.mp hj).1.elim (unique j bad)
    · exact pos
  have prodpos := Finset.prod_pos (s := Finset.univ)
    (f := fun i => a i * u (v (p i)) * u (v i)) (fun i _ => (steps i).2)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    (p.bijective.prod_comp (fun i => u (v i)))] at prodpos
  have nn := sq_nonneg (∏ i, u (v i))
  nlinarith [mul_nonpos_of_nonpos_of_nonneg prodneg.le nn]

/-- For every nonzero direction u, some coordinate has strictly negative
uᵢ(Au)ᵢ. This is the sign characterization of the P-matrix −A. -/
theorem admissible_sign_property {A : Interaction} (hn : ∀ i, A i i < 0)
    (ha : Admissible (graph A hn)) (u : State) (nonzero : u ≠ 0) :
    ∃ i, u i * (∑ j, A i j * u j) < 0 := by
  classical
  by_contra! fails
  obtain ⟨start,hs⟩ : ∃ i, u i ≠ 0 := by
    by_contra! all
    exact nonzero (funext all)
  let V := {i : Fin 6 // u i ≠ 0}
  have pred (i : V) : ∃ j : V, i.val ≠ j.val ∧ 0 < A i j * u i * u j := by
    by_contra! none
    let f := fun j => A i j * u i * u j
    have rest : (∑ j ∈ Finset.univ.erase i.val, f j) ≤ 0 := by
      apply Finset.sum_nonpos
      intro j hj
      by_cases h : u j = 0
      · simp [f,h]
      · exact none ⟨j,h⟩ (Finset.mem_erase.mp hj).1.symm
    have diag : f i < 0 := by
      dsimp [f]
      nlinarith [mul_neg_of_neg_of_pos (hn i) (sq_pos_of_ne_zero i.property)]
    have total := (Finset.sum_erase_add (s := Finset.univ) f (Finset.mem_univ i.val))
    have pos := fails i
    rw [Finset.mul_sum] at pos
    have eq : (∑ j, f j) = ∑ j, u i * (A i j * u j) := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp [f]
      ring
    linarith
  choose back hb using pred
  let w (n : ℕ) : V := back^[n] ⟨start,hs⟩
  let x (k : ℕ) := (w (6-k)).val
  apply no_signed_walk hn ha u x
  intro k hk
  have step : 6-k = (6-(k+1))+1 := by omega
  change (w (6-(k+1))).val ≠ (w (6-k)).val ∧
    0 < A (w (6-(k+1))) (w (6-k)) * u (w (6-(k+1))) * u (w (6-k))
  rw [step]
  simpa [w,Function.iterate_succ_apply'] using hb (w (6-(k+1)))

/-- A resident equilibrium on an autonomous initial set has the same
coordinates there as any full equilibrium. Species outside it may differ. -/
theorem initial_resident_agreement {A : Interaction} (hn : ∀ i, A i i < 0)
    (ha : Admissible (graph A hn)) (r x z : State) (U : Finset (Fin 6))
    (closed : ∀ i ∈ U, ∀ j ∉ U, A i j = 0)
    (resident : ∀ i ∈ U, perCapita A r x i = 0)
    (eq : ∀ i, perCapita A r z i = 0) : ∀ i ∈ U, x i = z i := by
  classical
  let v := fun j => if j ∈ U then x j - z j else 0
  have ker (i) (hi : i ∈ U) : (∑ j, A i j * v j) = 0 := by
    have rep : (∑ j, A i j * v j) = ∑ j, (A i j * x j - A i j * z j) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ∈ U
      · simp [v,hj,mul_sub]
      · simp [v,hj,closed i hi j hj]
    rw [rep,Finset.sum_sub_distrib]
    have e := resident i hi
    have f := eq i
    unfold perCapita at e f
    linarith
  have zero : v = 0 := by
    by_contra nz
    obtain ⟨i,hi⟩ := admissible_sign_property hn ha v nz
    by_cases h : i ∈ U
    · simp [ker i h] at hi
    · simp [v,h] at hi
  intro i hi
  have h := congrFun zero i
  simpa [v,hi,sub_eq_zero] using h

/-- Every proper feasible resident equilibrium has a missing species with
strictly positive invasion in the presence of a positive full equilibrium. -/
theorem missing_invader_of_admissible {A : Interaction} (hn : ∀ i, A i i < 0)
    (ha : Admissible (graph A hn)) (r x z : State) (S : Finset (Fin 6))
    (proper : S ≠ Finset.univ) (present : ∀ i ∈ S, perCapita A r x i = 0)
    (absent : ∀ i ∉ S, x i = 0) (pos : ∀ i, 0 < z i)
    (eq : ∀ i, perCapita A r z i = 0) : ∃ i ∉ S, 0 < perCapita A r x i := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, j ∉ S := by
    by_contra! all
    exact proper (Finset.eq_univ_of_forall all)
  let v := fun i => x i - z i
  have nz : v ≠ 0 := by
    intro zero
    have h := congrFun zero j
    simp [v,absent j hj,(pos j).ne'] at h
  obtain ⟨i,hi⟩ := admissible_sign_property hn ha v nz
  have diff : (∑ j, A i j * v j) = perCapita A r x i := by
    simp only [v,mul_sub,Finset.sum_sub_distrib,perCapita]
    have h := eq i
    unfold perCapita at h
    linarith
  rw [diff] at hi
  by_cases h : i ∈ S
  · simp [present i h] at hi
  · refine ⟨i,h,?_⟩
    have neg : v i < 0 := by simpa [v,absent i h] using pos i
    exact pos_of_mul_neg_right hi neg.le

end Maths.SixSpeciesClassification
