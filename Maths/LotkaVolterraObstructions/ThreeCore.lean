import Maths.LotkaVolterraObstructions.FamilyFlow
import Maths.LotkaVolterraObstructions.Positive
import Maths.LotkaVolterraObstructions.LogisticLimit

/-! Entropy estimates for the first three core populations on the cycle faces. -/
namespace RelayChain.ThreeCore

open Family Set Filter
open scoped Topology
noncomputable section

def OnFace {m : ℕ} (z : State m) (absent : Finset (Species m)) : Prop :=
  (∀ i ∈ absent, z i = 0) ∧ ∀ i ∉ absent, 0 < z i

def abAbsent (m : ℕ) : Finset (Species m) := {.inl 1, .inl 4}
def bcAbsent (m : ℕ) : Finset (Species m) := {.inl 4}
def eaAbsent (m : ℕ) : Finset (Species m) := {.inl 3}

def CoreLimits {m : ℕ} (x : ℝ → State m) (a : State m) : Prop :=
  Tendsto (fun t => x t (.inl 0)) atTop (𝓝 (a (.inl 0))) ∧
  Tendsto (fun t => x t (.inl 1)) atTop (𝓝 (a (.inl 1))) ∧
  Tendsto (fun t => x t (.inl 2)) atTop (𝓝 (a (.inl 2)))

theorem onFace_nonnegative {m : ℕ} {z : State m} {s : Finset (Species m)}
    (h : OnFace z s) : 0 ≤ z := by
  intro i
  by_cases hi : i ∈ s
  · simp [h.1 i hi]
  · exact (h.2 i hi).le

theorem onFace_forward {m : ℕ} {x : ℝ → State m} {s : Finset (Species m)}
    (hx : Solution x) (h : OnFace (x 0) s) {t : ℝ} (ht : 0 ≤ t) : OnFace (x t) s :=
  ⟨fun i hi => (Family.support hx i ht).1.mpr (h.1 i hi),
   fun i hi => (Family.support hx i ht).2.mpr (h.2 i hi)⟩

private theorem box {m : ℕ} {x : ℝ → State m} (hx : Solution x) (h₀ : 0 ≤ x 0)
    {t : ℝ} (ht : 0 ≤ t) : x t ∈ Icc 0 (Family.upper m (max 3 ‖x 0‖)) := by
  obtain ⟨y,_,_,bounds,unique⟩ := Family.global_solution (x 0) h₀
  rw [unique x rfl hx t ht]
  exact bounds t ht

private def residual {m : ℕ} (a z : State m) :=
  (z (.inl 0)-a (.inl 0))*rate a (.inl 0) +
  (1/2)*(z (.inl 1)-a (.inl 1))*rate a (.inl 1) +
  2*(z (.inl 2)-a (.inl 2))*rate a (.inl 2)

private def drift {m : ℕ} (a z : State m) :=
  (z (.inl 0)-a (.inl 0))*rate z (.inl 0) +
  (1/2)*(z (.inl 1)-a (.inl 1))*rate z (.inl 1) +
  2*(z (.inl 2)-a (.inl 2))*rate z (.inl 2)

private def sqError {m : ℕ} (a z : State m) :=
  (z (.inl 0)-a (.inl 0))^2 + (z (.inl 1)-a (.inl 1))^2 + (z (.inl 2)-a (.inl 2))^2

/-- Both reciprocal pairs cancel for the same three diagonal weights. -/
private theorem drift_eq {m : ℕ} (a z : State m) :
    drift a z = -sqError a z - (z (.inl 2)-a (.inl 2))^2 +
      6*(z (.inl 1)-a (.inl 1))*(z (.inl 3)-a (.inl 3)) + residual a z := by
  norm_num [drift,sqError,residual,rate,coreRates]
  ring

/-- At a zero target population the coordinate entropy is just the population.
This permits solutions identically zero in a face coordinate. -/
private theorem entropy_deriv {u : ℝ → ℝ} {t g a : ℝ} (ha : 0 ≤ a)
    (hu : HasDerivAt u (u t*g) t) (hp : 0 < a → 0 < u t) :
    HasDerivAt (fun s => Positive.coordinateEntropy a (u s)) ((u t-a)*g) t := by
  rcases ha.eq_or_lt with h | h
  · simpa [← h,Positive.coordinateEntropy] using hu
  · exact Positive.coordinateEntropy_derivative hu (hp h)

private theorem entropy_nonneg {u a : ℝ} (ha : 0 ≤ a) (hn : 0 ≤ u) (hp : 0 < a → 0 < u) :
    0 ≤ Positive.coordinateEntropy a u := by
  rcases ha.eq_or_lt with h | h
  · simpa [← h,Positive.coordinateEntropy] using hn
  · exact Positive.coordinateEntropy_nonneg h (hp h)

private theorem scalar_limit {u D : ℝ → ℝ} {a : ℝ} (hD : Tendsto D atTop (𝓝 0))
    (h : ∀ t, (u t-a)^2 ≤ D t) : Tendsto u atTop (𝓝 a) := by
  rw [Metric.tendsto_atTop] at hD ⊢
  intro ε hε
  obtain ⟨T, hT⟩ := hD (ε^2) (sq_pos_of_pos hε)
  refine ⟨T, fun t ht => ?_⟩
  have hi := hT t ht
  rw [Real.dist_eq,sub_zero] at hi
  exact abs_lt_of_sq_lt_sq ((h t).trans_lt ((le_abs_self _).trans_lt hi)) hε.le

private theorem core_limits {m : ℕ} {x : ℝ → State m} {a : State m}
    (hx : Solution x) (h₀ : 0 ≤ x 0) (ha : 0 ≤ a)
    (hp : ∀ i : Fin 5, 0 < a (.inl i) → 0 < x 0 (.inl i))
    (hres : ∀ t ≥ 0, residual a (x t) ≤ 0)
    {b C : ℝ} (hb : 0 < b) (hC : 0 < C)
    (hforce : ∀ t ≥ 0, |x t (.inl 3)-a (.inl 3)| ≤ C*Real.exp (-b*t)) :
    CoreLimits x a := by
  let U := Family.upper m (max 3 ‖x 0‖)
  let B := ‖U‖ + a (.inl 1)
  let K := 6*B*C
  have hB : 0 ≤ B := add_nonneg (norm_nonneg _) (ha _)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let E := fun t => Positive.coordinateEntropy (a (.inl 0)) (x t (.inl 0))
    + (1/2)*Positive.coordinateEntropy (a (.inl 1)) (x t (.inl 1))
    + 2*Positive.coordinateEntropy (a (.inl 2)) (x t (.inl 2))
    + (K/b)*Real.exp (-b*t)
  let e := fun t => drift a (x t) - K*Real.exp (-b*t)
  let slope := fun z : State m => 2*(z (.inl 0)-a (.inl 0))*field z (.inl 0) +
    2*(z (.inl 1)-a (.inl 1))*field z (.inl 1) + 2*(z (.inl 2)-a (.inl 2))*field z (.inl 2)
  have coord (i : Species m) (t : ℝ) (ht : 0 ≤ t) := hasDerivAt_pi.mp (hx t ht) i
  have positive (i : Fin 5) (t : ℝ) (ht : 0 ≤ t) (h : 0 < a (.inl i)) :=
    (Family.support hx (.inl i) ht).2.mpr (hp i h)
  have dD (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun t => sqError a (x t)) (slope (x t)) t := by
    have diff (i : Fin 5) := ((coord (.inl i) t ht).sub_const (a (.inl i))).pow 2
    convert ((diff 0).add (diff 1)).add (diff 2) using 1
    all_goals first | rfl | ring
  have dE (t : ℝ) (ht : 0 ≤ t) : HasDerivAt E (e t) t := by
    have term (i : Fin 5) := entropy_deriv (g := rate (x t) (.inl i)) (ha (.inl i))
      (coord (.inl i) t ht) (positive i t ht)
    have hg := (((hasDerivAt_id t).const_mul (-b)).exp).const_mul (K/b)
    have hsum := ((((term 0).add ((term 1).const_mul (1/2))).add ((term 2).const_mul 2)).add hg)
    convert hsum using 1
    all_goals first | rfl | dsimp [e, drift]; field_simp [hb.ne']; ring
  have epos (t : ℝ) (ht : 0 ≤ t) : 0 ≤ E t := by
    have term (i : Fin 5) := entropy_nonneg (ha (.inl i)) ((box hx h₀ ht).1 (.inl i)) (positive i t ht)
    dsimp only [E]
    have h₁ := term 0
    have h₂ := term 1
    have h₃ := term 2
    positivity
  have diss (t : ℝ) (ht : 0 ≤ t) : e t ≤ -sqError a (x t) := by
    have hxle : x t (.inl 1) ≤ ‖U‖ := ((box hx h₀ ht).2 _).trans
      ((le_abs_self _).trans (norm_le_pi_norm U (.inl 1)))
    have hdist : |x t (.inl 1)-a (.inl 1)| ≤ B := by
      rw [abs_le]; dsimp only [B]
      have nx : (0 : ℝ) ≤ x t (.inl 1) := (box hx h₀ ht).1 _
      have na : (0 : ℝ) ≤ a (.inl 1) := ha _
      constructor <;> linarith only [nx, na, hxle, norm_nonneg U]
    have bound : 6*(x t (.inl 1)-a (.inl 1))*(x t (.inl 3)-a (.inl 3)) ≤ K*Real.exp (-b*t) := by
      have hprod := (le_abs_self ((x t (.inl 1)-a (.inl 1))*(x t (.inl 3)-a (.inl 3)))).trans
        ((abs_mul ..).le.trans (mul_le_mul hdist (hforce t ht) (abs_nonneg _) hB))
      dsimp [K]
      linarith only [hprod]
    dsimp only [e]; rw [drift_eq]
    linarith [sq_nonneg (x t (.inl 2)-a (.inl 2)), hres t ht]
  have hc (i : Species m) : Continuous (fun z : State m => field z i) :=
    (continuous_apply i).comp (smooth_field m).continuous
  have hsc : Continuous slope := by dsimp [slope]; fun_prop
  obtain ⟨lb,hlb⟩ := (isCompact_Icc.image hsc : IsCompact (slope '' Icc 0 U)).bddBelow
  have lim : Tendsto (fun t => sqError a (x t)) atTop (𝓝 0) :=
    Positive.dissipation_tendsto_zero (M := max 1 (-lb)) (lt_of_lt_of_le zero_lt_one (le_max_left ..))
      dE dD epos (fun t _ => by unfold sqError; positivity) diss (fun t ht => by
        have h := hlb (Set.mem_image_of_mem slope (box hx h₀ ht))
        linarith [le_max_right (1:ℝ) (-lb)])
  refine ⟨scalar_limit lim (fun t => ?_), scalar_limit lim (fun t => ?_), scalar_limit lim (fun t => ?_)⟩
  all_goals unfold sqError; nlinarith [sq_nonneg (x t (.inl 0)-a (.inl 0)),
    sq_nonneg (x t (.inl 1)-a (.inl 1)), sq_nonneg (x t (.inl 2)-a (.inl 2))]

/-- With x₄ present and x₅ absent, x₄ tends exponentially to one. -/
theorem fourth_when_fifth_absent {m : ℕ} {x : ℝ → State m} {s : Finset (Species m)}
    (hx : Solution x) (h₀ : OnFace (x 0) s) (fourth : .inl 3 ∉ s) (fifth : .inl 4 ∈ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ≥ 0, |x t (.inl 3)-1| ≤ C*Real.exp (-t) := by
  apply RelayChain.logistic_unit_error
    (fun t ht => (onFace_forward hx h₀ ht).2 _ fourth)
    (fun t ht => (box hx (onFace_nonnegative h₀) ht).2 (.inl 3))
  intro t ht
  have h₅ := (onFace_forward hx h₀ ht).1 _ fifth
  simpa [field,rate,coreRates,h₅] using (hasDerivAt_pi.mp (hx t ht) (.inl 3))

/-- Every relative-interior orbit in the A→B union face tends to the three
core coordinates of B. -/
theorem easyAB {m : ℕ} {x : ℝ → State m} (hx : Solution x) (h₀ : OnFace (x 0) (abAbsent m)) :
    CoreLimits x (node m 1) := by
  obtain ⟨C,hC,hf⟩ := fourth_when_fifth_absent hx h₀ (by simp [abAbsent]) (by simp [abAbsent])
  apply core_limits (b := 1) (C := C) hx (onFace_nonnegative h₀) (node_nonnegative m 1) _ _ one_pos hC
  · intro t ht
    simpa [node,lift,nodeCore] using hf t ht
  · intro i hi
    fin_cases i <;> norm_num [node,lift,nodeCore] at hi <;> exact h₀.2 _ (by simp [abAbsent])
  · intro t ht
    have hz := (onFace_forward hx h₀ ht).1 (.inl 1) (by simp [abAbsent])
    simp only [residual,node_rate,Sum.elim_inl]
    norm_num [invasionTable,node,lift,nodeCore,hz]

/-- Every relative-interior orbit in the B→C union face tends to the three
core coordinates of C, including extinction of x₃. -/
theorem easyBC {m : ℕ} {x : ℝ → State m} (hx : Solution x) (h₀ : OnFace (x 0) (bcAbsent m)) :
    CoreLimits x (node m 2) := by
  obtain ⟨C,hC,hf⟩ := fourth_when_fifth_absent hx h₀ (by simp [bcAbsent]) (by simp [bcAbsent])
  apply core_limits (b := 1) (C := C) hx (onFace_nonnegative h₀) (node_nonnegative m 2) _ _ one_pos hC
  · intro t ht
    simpa [node,lift,nodeCore] using hf t ht
  · intro i hi
    fin_cases i <;> norm_num [node,lift,nodeCore] at hi <;> exact h₀.2 _ (by simp [bcAbsent])
  · intro t ht
    have hn : (0 : ℝ) ≤ x t (.inl 2) := (onFace_nonnegative (onFace_forward hx h₀ ht)) _
    simp only [residual,node_rate,Sum.elim_inl]
    norm_num [invasionTable,node,lift,nodeCore]
    linarith

/-- Every relative-interior orbit in the E→A union face tends to the three
core coordinates of A, including extinction of x₂. -/
theorem easyEA {m : ℕ} {x : ℝ → State m} (hx : Solution x) (h₀ : OnFace (x 0) (eaAbsent m)) :
    CoreLimits x (node m 0) := by
  apply core_limits (b := 1) (C := 1) hx (onFace_nonnegative h₀) (node_nonnegative m 0) _ _ one_pos one_pos
  · intro t ht
    have hz := (onFace_forward hx h₀ ht).1 (.inl 3) (by simp [eaAbsent])
    simpa [node,lift,nodeCore,hz] using (Real.exp_pos (-t)).le
  · intro i hi
    fin_cases i <;> norm_num [node,lift,nodeCore] at hi <;> exact h₀.2 _ (by simp [eaAbsent])
  · intro t ht
    have hn : (0 : ℝ) ≤ x t (.inl 1) := (onFace_nonnegative (onFace_forward hx h₀ ht)) _
    simp only [residual,node_rate,Sum.elim_inl]
    norm_num [invasionTable,node,lift,nodeCore]
    linarith

end
end RelayChain.ThreeCore

#print axioms RelayChain.ThreeCore.easyAB
#print axioms RelayChain.ThreeCore.easyBC
#print axioms RelayChain.ThreeCore.easyEA
