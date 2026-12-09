import Maths.LotkaVolterraObstructions.Positive
import Mathlib.Data.Finset.Sort

/-! Diagonal stability for forests given in a leaf order. Each newly added
vertex has at most one earlier neighbour. Either direction of an edge may be
absent. Reciprocal nonzero entries must have opposite signs. -/

namespace RelayChain.Forest
open RelayChain.Positive
noncomputable section

private theorem choose_weight (p q h : ℝ) (hh : 0 < h) (hop : p*q ≤ 0) :
    ∃ w > 0, (w*p+q)^2 ≤ h*w := by
  by_cases hp : p = 0
  · subst p
    refine ⟨1 + q^2/h, by positivity, ?_⟩
    field_simp
    nlinarith
  by_cases hq : q = 0
  · subst q
    refine ⟨h/(1+p^2), by positivity, ?_⟩
    rw [add_zero]
    field_simp
    nlinarith [sq_nonneg p, sq_nonneg h]
  have hneg : p*q < 0 := lt_of_le_of_ne hop (mul_ne_zero hp hq)
  have pos : 0 < -q/p := by
    rcases mul_neg_iff.mp hneg with h | h
    · exact div_pos (neg_pos.mpr h.2) h.1
    · exact div_pos_of_neg_of_neg (neg_neg_of_pos h.2) h.1
  refine ⟨-q/p, pos, ?_⟩
  rw [div_mul_cancel₀ _ hp, neg_add_cancel]
  simpa using (mul_nonneg hh.le pos.le)

private def initMatrix {n : ℕ} (B : Fin (n+1) → Fin (n+1) → ℝ) (i j : Fin n) :=
  B i.castSucc j.castSucc

def Adjacent {n : ℕ} (B : Fin n → Fin n → ℝ) (i j : Fin n) : Prop :=
  B i j ≠ 0 ∨ B j i ≠ 0

def LeafOrder {n : ℕ} (B : Fin n → Fin n → ℝ) : Prop :=
  ∀ (v i j : Fin n), i < v → j < v → Adjacent B v i → Adjacent B v j → i = j

private theorem quadratic_step {n : ℕ} (B : Fin (n+1) → Fin (n+1) → ℝ)
    (d : Fin n → ℝ) (w : ℝ) (v : Fin (n+1) → ℝ) :
    quadratic B (Fin.lastCases w d) v =
      quadratic (initMatrix B) d (fun i => v i.castSucc) +
      w * B (Fin.last n) (Fin.last n) * (v (Fin.last n))^2 +
      (∑ i : Fin n, (w * B (Fin.last n) i.castSucc +
        d i * B i.castSucc (Fin.last n)) * v i.castSucc) * v (Fin.last n) := by
  unfold quadratic initMatrix
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
  simp_rw [Fin.sum_univ_castSucc (f := fun j : Fin (n+1) => B _ j * v j)]
  simp_rw [mul_add, Finset.sum_add_distrib, add_mul, Finset.sum_add_distrib]
  ring_nf
  simp [Finset.mul_sum, mul_comm, mul_left_comm]
  abel

/-- A forest in a leaf ordering is diagonally stable for every realization of
the indicated signs. We construct both positive weights and a coercive margin. -/
theorem diagonal_weights : ∀ {n : ℕ} (B : Fin n → Fin n → ℝ)
    (_ : ∀ i, B i i < 0) (_ : ∀ i j, i ≠ j → B i j * B j i ≤ 0)
    (_ : LeafOrder B), ∃ (d : Fin n → ℝ) (c : ℝ), (∀ i, 0 < d i) ∧ 0 < c ∧ Coercive B d c := by
  intro n
  induction n with
  | zero =>
    intro B _ _ _
    refine ⟨fun _ => 1,1,fun _ => zero_lt_one,zero_lt_one,fun v => ?_⟩
    simp [quadratic]
  | succ n ih =>
    intro B hdiag hopp hord
    let A := initMatrix B
    have ha (i : Fin n) : A i i < 0 := hdiag _
    have ho (i j : Fin n) (hij : i ≠ j) : A i j * A j i ≤ 0 :=
      hopp _ _ (by simpa using hij)
    have ht : LeafOrder A := by
      intro v i j hi hj hvi hvj
      exact Fin.castSucc_injective _ (hord v.castSucc i.castSucc j.castSucc
        (by simpa using hi) (by simpa using hj) hvi hvj)
    obtain ⟨d,c,hd,hc,cert⟩ := ih A ha ho ht
    let last := Fin.last n
    let b := -B last last
    have hb : 0 < b := neg_pos.mpr (hdiag _)
    have leaf : ∀ i j : Fin n, Adjacent B last i.castSucc → Adjacent B last j.castSucc → i=j := by
      intro i j hi hj
      exact Fin.castSucc_injective _ (hord _ _ _ (Fin.castSucc_lt_last i)
        (Fin.castSucc_lt_last j) hi hj)
    have weights : ∃ w > 0, ∀ v : Fin n → ℝ,
        (∑ i, (w*B last i.castSucc + d i*B i.castSucc last)*v i)^2 ≤
        (c*b*w) * ∑ i, (v i)^2 := by
      by_cases hex : ∃ j : Fin n, Adjacent B last j.castSucc
      · obtain ⟨j,hj⟩ := hex
        have oppos := hopp last j.castSucc (Fin.castSucc_lt_last j).ne'
        have sign : B last j.castSucc * (d j * B j.castSucc last) ≤ 0 := by
          nlinarith only [mul_nonpos_of_nonneg_of_nonpos (hd j).le oppos]
        obtain ⟨w,hw,hbound⟩ := choose_weight (B last j.castSucc)
          (d j * B j.castSucc last) (c*b) (mul_pos hc hb) sign
        refine ⟨w,hw,fun v => ?_⟩
        rw [Finset.sum_eq_single j]
        · rw [mul_pow]
          gcongr
          exact Finset.single_le_sum (s := Finset.univ) (fun i _ => sq_nonneg (v i)) (Finset.mem_univ j)
        · intro i _ hij
          have h : ¬ Adjacent B last i.castSucc := fun h => hij (leaf _ _ h hj)
          change ¬ (_ ≠ 0 ∨ _ ≠ 0) at h
          push Not at h
          simp [h.1,h.2]
        · simp
      · refine ⟨1,zero_lt_one,fun v => ?_⟩
        push Not at hex
        have zeros (i : Fin n) : B last i.castSucc = 0 ∧ B i.castSucc last = 0 := by
          have h := hex i
          simpa [Adjacent,not_or] using h
        simp only [(zeros _).1, (zeros _).2, mul_zero, add_zero, zero_mul,
          Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_one]
        positivity
    obtain ⟨w,hw,cross⟩ := weights
    let c' := min c (w*b)/2
    have hc' : 0 < c' := half_pos (lt_min hc (mul_pos hw hb))
    have pos : ∀ k : Fin (n+1), (0 : ℝ) < Fin.lastCases (motive := fun _ : Fin (n+1) => ℝ) w d k := by
      intro k
      refine Fin.lastCases (motive := fun i => (0 : ℝ) < Fin.lastCases (motive := fun _ : Fin (n+1) => ℝ) w d i) ?_ (fun i => ?_) k
      · simpa using hw
      · simpa using hd i
    refine ⟨Fin.lastCases w d, c', pos, hc', fun v => ?_⟩
    let S := ∑ i : Fin n, (v i.castSucc)^2
    let z := v last
    let u := ∑ i : Fin n, (w*B last i.castSucc + d i*B i.castSucc last)*v i.castSucc
    have hu : u^2 ≤ (c*b*w)*S := cross _
    have old : quadratic A d (fun i => v i.castSucc) ≤ -c*S := cert _
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hu2 : 2*(u*z) ≤ c*S + w*b*z^2 := by
      have h := sq_nonneg (u - (w*b)*z)
      have hb' := mul_pos hw hb
      apply (le_of_mul_le_mul_left _ hb')
      nlinarith only [h, hu]
    rw [quadratic_step, Fin.sum_univ_castSucc (f := fun i => v i ^ 2)]
    change quadratic A d (fun i => v i.castSucc) + w * B last last * z^2 + u*z ≤ -c' * (S + z^2)
    have hdg : B last last = -b := by simp [b]
    rw [hdg]
    have hmin1 := min_le_left c (w*b)
    have hmin2 := min_le_right c (w*b)
    dsimp [c']
    nlinarith only [old,hu2,mul_le_mul_of_nonneg_right hmin1 hS,
      mul_le_mul_of_nonneg_right hmin2 (sq_nonneg z)]

/-- Arbitrary finite species labels can use any injective natural-number
ranking with at most one earlier neighbour at each vertex. -/
theorem ranked_weights {V : Type*} [Fintype V] (B : V → V → ℝ)
    (diag : ∀ i, B i i < 0) (opp : ∀ i j, i ≠ j → B i j * B j i ≤ 0)
    (rank : V ↪ ℕ) (parent : ∀ v i j, rank i < rank v → rank j < rank v →
      (B v i ≠ 0 ∨ B i v ≠ 0) → (B v j ≠ 0 ∨ B j v ≠ 0) → i = j) :
    ∃ (d : V → ℝ) (c : ℝ), (∀ i, 0 < d i) ∧ 0 < c ∧ Coercive B d c := by
  classical
  let : LinearOrder V := LinearOrder.lift' rank rank.injective
  let iso := (Finset.univ : Finset V).orderIsoOfFin (Finset.card_univ)
  let e : Fin (Fintype.card V) ≃ V := iso.toEquiv.trans (Equiv.subtypeUnivEquiv fun i => Finset.mem_univ i)
  let A i j := B (e i) (e j)
  have inc {i j} (h : i < j) : rank (e i) < rank (e j) := iso.strictMono h
  have leaf : LeafOrder A := by
    intro v i j hi hj hvi hvj
    exact e.injective (parent (e v) (e i) (e j) (inc hi) (inc hj) hvi hvj)
  obtain ⟨d,c,hd,hc,hcert⟩ := diagonal_weights A (fun i => diag _)
    (fun i j hij => opp _ _ (e.injective.ne hij)) leaf
  let weights (v : V) := d (e.symm v)
  refine ⟨weights,c,fun v => hd _,hc,fun u => ?_⟩
  have eqsum : (∑ i, ((u ∘ e) i)^2) = ∑ v, (u v)^2 := e.sum_comp (fun v => (u v)^2)
  have eqq : quadratic A d (u ∘ e) = quadratic B weights u := by
    unfold quadratic
    rw [← e.sum_comp (fun i => weights i * u i * ∑ j, B i j * u j)]
    apply Finset.sum_congr rfl
    intro i _
    have hi := e.sum_comp (fun v => B (e i) v * u v)
    simpa [A,weights,Function.comp_def] using congrArg (d i * u (e i) * ·) hi
  have h := hcert (u ∘ e)
  rw [eqsum,eqq] at h
  exact h

/-- With a saturated target, the same forest certificate constructs a global
positive trajectory converging to that possibly boundary equilibrium. -/
theorem ranked_attraction {V : Type*} [Fintype V] (B : V → V → ℝ)
    (diag : ∀ i, B i i < 0) (opp : ∀ i j, i ≠ j → B i j * B j i ≤ 0)
    (rank : V ↪ ℕ) (parent : ∀ v i j, rank i < rank v → rank j < rank v →
      (B v i ≠ 0 ∨ B i v ≠ 0) → (B v j ≠ 0 ∨ B j v ≠ 0) → i = j)
    (r a : V → ℝ) (ha : ∀ i, 0 ≤ a i) (hsat : ∀ i, growth B r a i ≤ 0)
    (heq : ∀ i, a i * growth B r a i = 0) (z : V → ℝ) (hz : ∀ i, 0 < z i) :
    ∃ x, x 0 = z ∧ Solution B r x ∧ (∀ t ≥ 0, ∀ i, 0 < x t i) ∧
      Filter.Tendsto x Filter.atTop (nhds a) ∧
      ∀ y, y 0 = z → Solution B r y → Set.EqOn y x (Set.Ici 0) := by
  obtain ⟨d,c,hd,hc,hcert⟩ := ranked_weights B diag opp rank parent
  obtain ⟨x,x0,xpos,xode⟩ := global_solution hd hc hcert ha hsat heq z hz
  exact ⟨x,x0,xode,xpos,saturated_convergence hd hc hcert ha hsat heq xpos xode,
    fun _ y0 yode _ ht => forward_unique yode xode (y0.trans x0.symm) ht⟩

/-- The full positive conclusion for a labelled matrix admitting a forest rank.
The initial condition is arbitrary and no trajectory is an input. -/
theorem ranked_permanence {V : Type*} [Fintype V] (B : V → V → ℝ)
    (diag : ∀ i, B i i < 0) (opp : ∀ i j, i ≠ j → B i j * B j i ≤ 0)
    (rank : V ↪ ℕ) (parent : ∀ v i j, rank i < rank v → rank j < rank v →
      (B v i ≠ 0 ∨ B i v ≠ 0) → (B v j ≠ 0 ∨ B j v ≠ 0) → i = j)
    (r a : V → ℝ) (ha : ∀ i, 0 < a i) (heq : ∀ i, growth B r a i = 0)
    (z : V → ℝ) (hz : ∀ i, 0 < z i) :
    ∃ x, x 0 = z ∧ Solution B r x ∧ (∀ t ≥ 0, ∀ i, 0 < x t i) ∧
      Filter.Tendsto x Filter.atTop (nhds a) ∧
      (∀ᶠ t in Filter.atTop, ∀ i, a i/2 < x t i ∧ x t i < 2*a i) ∧
      ∀ y, y 0 = z → Solution B r y → Set.EqOn y x (Set.Ici 0) := by
  obtain ⟨d,c,hd,hc,hcert⟩ := ranked_weights B diag opp rank parent
  apply positive_equilibrium_permanence hd _ ha heq z hz
  intro v hv
  have hs : 0 < ∑ i, (v i)^2 := by
    by_contra! hn
    apply hv
    funext i
    have h := Finset.single_le_sum (s := Finset.univ) (f := fun j => (v j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    change v i = 0
    nlinarith
  exact (hcert v).trans_lt (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) hs)

end
end RelayChain.Forest

#print axioms RelayChain.Forest.ranked_attraction
#print axioms RelayChain.Forest.ranked_permanence
