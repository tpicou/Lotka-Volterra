import Maths.SixSpeciesClassification.Hybrid.Permanence

/-! One logarithmic lower barrier for the original LV equations. Matrix
entries are B j k for an interaction from k to j. A determinant wall
uses M = −B, so the required sign on the raw B columns away from i is
nonnegative. Zero entries of h impose no positivity conditions. -/
namespace Maths.SixSpeciesClassification.Hybrid.LogWall
open Maths.Counterexample
open Set Filter
noncomputable section

def offset (r h : State) : ℝ := ∑ j, h j * r j

def column (B : Interaction) (h : State) (k : Species) : ℝ := ∑ j, h j * B j k

def score (h z : State) : ℝ := ∑ j, h j * Real.log (z j)

/-- The threshold is chosen separately for each realization and upper
box, before quantifying over initial states or paths. -/
def radius (B : Interaction) (r h : State) (i : Species) : ℝ :=
  (offset r h / 2) / (1 + |column B h i|)

def threshold (B : Interaction) (r h : State) (i : Species) (R : ℝ) : ℝ :=
  h i * Real.log (radius B r h i) + ∑ j ∈ Finset.univ.erase i, h j * Real.log R

def region (h : State) (i : Species) (b : ℝ) : Set State :=
  {z | Real.exp b * (∏ j ∈ Finset.univ.erase i, (z j) ^ (-h j)) ≤ (z i) ^ (h i)}

def Live (h z : State) : Prop := ∀ j, h j ≠ 0 → 0 < z j

/-- A support may meet the closed region only when the presence of
every negative-weight species implies the presence of i. -/
def Guard (h : State) (i : Species) (z : State) : Prop :=
  (∀ j, h j < 0 → 0 < z j) → 0 < z i

variable {B : Interaction} {r h : State} {i : Species} {R : ℝ}

theorem closed (pos : 0 < h i) (others : ∀ j, i ≠ j → h j ≤ 0) (b : ℝ) :
    IsClosed (region h i b) := by
  unfold region
  apply isClosed_le
  · apply Continuous.const_mul
    apply continuous_finsetProd
    intro j hj
    exact (Real.continuous_rpow_const (neg_nonneg.mpr
      (others j (Finset.mem_erase.mp hj).1.symm))).comp (continuous_apply j)
  · exact (Real.continuous_rpow_const pos.le).comp (continuous_apply i)

theorem region_iff {z : State} (pos : 0 < h i) (live : Live h z) (b : ℝ) :
    z ∈ region h i b ↔ b ≤ score h z := by
  have prod : (∏ j ∈ Finset.univ.erase i, (z j) ^ (-h j)) =
      Real.exp (∑ j ∈ Finset.univ.erase i, -(h j * Real.log (z j))) := by
    rw [Real.exp_sum]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hz : h j = 0
    · simp [hz]
    · rw [Real.rpow_def_of_pos (live j hz)]
      congr 1
      ring
  change Real.exp b * _ ≤ (z i) ^ (h i) ↔ _
  rw [prod,← Real.exp_add,Real.rpow_def_of_pos (live i pos.ne'),Real.exp_le_exp,
    Finset.sum_neg_distrib,score,← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  constructor <;> intro hle <;> linarith only [hle]

theorem guard_of_mem {z : State} {b : ℝ} (pos : 0 < h i)
    (others : ∀ j, i ≠ j → h j ≤ 0) (nn : 0 ≤ z i)
    (mem : z ∈ region h i b) : Guard h i z := by
  intro present
  have good : 0 < ∏ j ∈ Finset.univ.erase i, (z j) ^ (-h j) := by
    apply Finset.prod_pos
    intro j hj
    by_cases zero : h j = 0
    · simp [zero]
    · exact Real.rpow_pos_of_pos (present j
        (lt_of_le_of_ne (others j (Finset.mem_erase.mp hj).1.symm) zero)) _
  have strict : 0 < (z i) ^ (h i) := (mul_pos (Real.exp_pos b) good).trans_le mem
  exact nn.lt_of_ne' (fun e => strict.ne' (by rw [e,Real.zero_rpow pos.ne']))

/-- Closedness, rather than a statement about convergence of individual
positive orbits, passes the exclusion to arbitrary closed limit sets. -/
theorem guard_on_closure {Y : Set State} {b : ℝ} (pos : 0 < h i)
    (others : ∀ j, i ≠ j → h j ≤ 0) (inside : Y ⊆ region h i b)
    {z : State} (limit : z ∈ closure Y) (nn : 0 ≤ z i) : Guard h i z :=
  guard_of_mem pos others nn (closure_minimal inside (closed pos others b) limit)

theorem excludes_support {z : State} {S : Face} (guard : Guard h i z) (miss : i ∉ S)
    (absent : ∀ j, j ∉ S → j ≠ i → h j = 0)
    (resident : ∀ j ∈ S, 0 < z j) (zero : ∀ j ∉ S, z j = 0) (pos : 0 < h i) : False := by
  have live : ∀ j, h j < 0 → 0 < z j := by
    intro j neg
    apply resident j
    by_contra out
    have diff : j ≠ i := by rintro rfl; exact neg.not_gt pos
    exact neg.ne (absent j out diff)
  exact (guard live).ne' (zero i miss)

theorem growth_identity (B : Interaction) (r h z : State) :
    (∑ j, h j * perCapita B r z j) = offset r h + ∑ k, column B h k * z k := by
  simp only [perCapita,mul_add,Finset.sum_add_distrib,offset,Finset.mul_sum,column,
    Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem score_forces_small (pos : 0 < h i) (others : ∀ j, i ≠ j → h j ≤ 0)
    (delta : 0 < offset r h) {z : State} (live : Live h z) (upper : ∀ j, z j ≤ R)
    (low : score h z ≤ threshold B r h i R) : z i ≤ radius B r h i := by
  have bound : (∑ j ∈ Finset.univ.erase i, h j * Real.log R) ≤
      ∑ j ∈ Finset.univ.erase i, h j * Real.log (z j) := by
    apply Finset.sum_le_sum
    intro j hj
    by_cases zero : h j = 0
    · simp [zero]
    · exact mul_le_mul_of_nonpos_left (Real.log_le_log (live j zero) (upper j))
        (others j (Finset.mem_erase.mp hj).1.symm)
  have rad : 0 < radius B r h i :=
    div_pos (half_pos delta) (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _))
  rw [score,← Finset.sum_erase_add _ _ (Finset.mem_univ i),threshold] at low
  apply (Real.log_le_log_iff (live i pos.ne') rad).mp
  exact le_of_not_gt fun gt => by
    linarith only [low,bound,mul_lt_mul_of_pos_left gt pos]

theorem growth_lower (_delta : 0 < offset r h)
    (residual : ∀ k, k ≠ i → 0 ≤ column B h k)
    {z : State} (nn : ∀ k, 0 ≤ z k) (small : z i ≤ radius B r h i) :
    offset r h / 2 ≤ ∑ j, h j * perCapita B r z j := by
  have rest : 0 ≤ ∑ k ∈ Finset.univ.erase i, column B h k * z k :=
    Finset.sum_nonneg fun k hk =>
      mul_nonneg (residual k (Finset.mem_erase.mp hk).1) (nn k)
  have denom : 0 < 1 + |column B h i| :=
    add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)
  have loss := (le_div_iff₀ denom).mp small
  have compare := mul_le_mul_of_nonneg_left (neg_abs_le (column B h i)) (nn i)
  rw [growth_identity,← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  linarith only [loss,compare,rest,nn i]

/-- Compare with a constant barrier and, until entry, a rising line. -/
private theorem lower_wall {y dy : ℝ → ℝ} {b a : ℝ} (ha : 0 < a)
    (hd : ∀ t, 0 ≤ t → HasDerivAt y (dy t) t)
    (inward : ∀ t, 0 ≤ t → y t ≤ b → a ≤ dy t) :
    (∀ s t, 0 ≤ s → s ≤ t → b ≤ y s → b ≤ y t) ∧
    ∀ᶠ t in atTop, b ≤ y t := by
  have keep (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (start : b ≤ y s) : b ≤ y t := by
    apply neg_le_neg_iff.mp
    apply image_le_of_deriv_right_lt_deriv_boundary (f := fun u => -y u) (f' := fun u => -dy u)
      (a := s) (b := t) (B := fun _ => -b) (B' := fun _ => 0)
      (fun u hu => (hd u (hs.trans hu.1)).neg.continuousAt.continuousWithinAt)
      (fun u hu => (hd u (hs.trans hu.1)).neg.hasDerivWithinAt) (neg_le_neg start)
      (fun u => hasDerivAt_const u (-b)) _ ⟨hst,le_rfl⟩
    intro u hu he
    exact neg_lt_zero.mpr (ha.trans_le (inward u (hs.trans hu.1) (neg_le_neg_iff.mp he.ge)))
  refine ⟨keep,?_⟩
  suffices hit : ∃ s : ℝ, 0 ≤ s ∧ b ≤ y s by
    obtain ⟨s,hs,hb⟩ := hit
    exact (eventually_ge_atTop s).mono fun t ht => keep s t hs ht hb
  by_contra! miss
  let T := (b-y 0)/a+1
  have hT : 0 ≤ T := by
    dsimp [T]
    linarith only [div_pos (sub_pos.mpr (miss 0 le_rfl)) ha]
  have est := image_le_of_deriv_right_lt_deriv_boundary
    (f := fun t => -y t) (f' := fun t => -dy t)
    (a := 0) (b := 2*T) (B := fun t => -y 0-(a/2)*t) (B' := fun _ => -(a/2))
    (fun u hu => (hd u hu.1).neg.continuousAt.continuousWithinAt)
    (fun u hu => (hd u hu.1).neg.hasDerivWithinAt) (by simp)
    (fun u => by simpa using ((hasDerivAt_id u).const_mul (a/2)).const_sub (-y 0))
    (fun u hu _ => neg_lt_neg ((half_lt_self ha).trans_le (inward u hu.1 (miss u hu.1).le)))
    (x := 2*T) ⟨by linarith,le_rfl⟩
  have Tval : a*T = b-y 0+a := by dsimp [T]; field_simp
  linarith only [est,Tval,ha,miss (2*T) (by linarith)]

/-- The path only needs to solve the ODE at strictly positive times.
This is the regularity of a compact box model, including at its initial
time where the model may extend trajectories by a constant to the left. -/
structure Path (B : Interaction) (r : State) (R : ℝ) (x : ℝ → State) : Prop where
  continuous : Continuous x
  nn : ∀ t ≥ 0, ∀ j, 0 ≤ x t j
  upper : ∀ t ≥ 0, ∀ j, x t j ≤ R
  ode : ∀ t > 0, ∀ j, HasDerivAt (fun s => x s j) (x t j * perCapita B r (x t) j) t

namespace Path
variable {x : ℝ → State} (p : Path B r R x)
include p

private theorem rate_continuous (j : Species) : Continuous fun t => perCapita B r (x t) j := by
  unfold perCapita
  apply Continuous.const_add
  apply continuous_finsetSum
  intro k _
  exact ((continuous_apply k).comp p.continuous).const_mul _

theorem evolution (t : ℝ) (ht : 0 ≤ t) (j : Species) :
    x t j = x 0 j * Real.exp (∫ s in (0:ℝ)..t, perCapita B r (x s) j) :=
  TerminalTrap.coordinate_evolution (fun s => x s j) (fun s => perCapita B r (x s) j)
    ((continuous_apply j).comp p.continuous)
    (p.rate_continuous j) ht (fun s hs => p.ode s hs.1 j)

theorem positive_iff (t : ℝ) (ht : 0 ≤ t) (j : Species) :
    0 < x t j ↔ 0 < x 0 j := by
  rw [p.evolution t ht j,mul_pos_iff_of_pos_right (Real.exp_pos _)]

theorem live_iff (h : State) (t : ℝ) (ht : 0 ≤ t) : Live h (x t) ↔ Live h (x 0) :=
  ⟨fun live j hj => (p.positive_iff t ht j).mp (live j hj),
   fun live j hj => (p.positive_iff t ht j).mpr (live j hj)⟩

/-- Integrating the raw coordinate equations supplies a differentiable
representative of the score through time zero. -/
theorem score_entry (pos : 0 < h i) (others : ∀ j, i ≠ j → h j ≤ 0)
    (delta : 0 < offset r h) (residual : ∀ k, k ≠ i → 0 ≤ column B h k)
    (live : Live h (x 0)) :
    let b := threshold B r h i R
    (∀ s t, 0 ≤ s → s ≤ t → b ≤ score h (x s) → b ≤ score h (x t)) ∧
      ∀ᶠ t in atTop, b ≤ score h (x t) := by
  let y := fun t => ∑ j, h j * (Real.log (x 0 j) +
      ∫ s in (0:ℝ)..t, perCapita B r (x s) j)
  let dy := fun t => ∑ j, h j * perCapita B r (x t) j
  have same (t) (ht : 0 ≤ t) : y t = score h (x t) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases zero : h j = 0
    · simp [zero]
    · rw [p.evolution t ht j, Real.log_mul (live j zero).ne' (Real.exp_pos _).ne',
        Real.log_exp]
  have deriv (t : ℝ) (_ : 0 ≤ t) : HasDerivAt y (dy t) t := by
    apply HasDerivAt.fun_sum
    intro j _
    exact (((p.rate_continuous j).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add
      (Real.log (x 0 j))).const_mul (h j)
  have gain (t) (ht : 0 ≤ t) (low : y t ≤ threshold B r h i R) : offset r h / 2 ≤ dy t := by
    rw [same t ht] at low
    exact growth_lower delta residual (p.nn t ht) (score_forces_small pos others delta
      ((p.live_iff h t ht).mpr live) (p.upper t ht) low)
  obtain ⟨keep,hit⟩ := lower_wall (half_pos delta) deriv gain
  constructor
  · intro s t hs st start
    rw [← same t (hs.trans st)]
    exact keep s t hs st ((same s hs).symm ▸ start)
  · filter_upwards [eventually_ge_atTop (0:ℝ),hit] with t ht hhit
    exact (same t ht) ▸ hhit

/-- The full barrier statement, including faces on which a negative-weight
coordinate is absent. Such faces satisfy the inequality identically. -/
theorem entry (pos : 0 < h i) (others : ∀ j, i ≠ j → h j ≤ 0)
    (delta : 0 < offset r h) (residual : ∀ k, k ≠ i → 0 ≤ column B h k)
    (guard : Guard h i (x 0)) :
    let W := region h i (threshold B r h i R)
    (∀ s t, 0 ≤ s → s ≤ t → x s ∈ W → x t ∈ W) ∧ ∀ᶠ t in atTop, x t ∈ W := by
  by_cases present : ∀ j, h j < 0 → 0 < x 0 j
  · have live : Live h (x 0) := by
      intro j ne
      by_cases same : i = j
      · subst j
        exact guard present
      · exact present j (lt_of_le_of_ne (others j same) ne)
    obtain ⟨keep,hit⟩ := p.score_entry pos others delta residual live
    constructor
    · intro s t hs st start
      apply (region_iff pos ((p.live_iff h t (hs.trans st)).mpr live) _).mpr
      exact keep s t hs st ((region_iff pos ((p.live_iff h s hs).mpr live) _).mp start)
    · filter_upwards [eventually_ge_atTop (0:ℝ),hit] with t ht hhit
      exact (region_iff pos ((p.live_iff h t ht).mpr live) _).mpr hhit
  · push Not at present
    obtain ⟨j,neg,hj⟩ := present
    have all (t : ℝ) (ht : 0 ≤ t) : x t ∈ region h i (threshold B r h i R) := by
      have zero : x t j = 0 := le_antisymm
        (le_of_not_gt fun h => hj.not_gt ((p.positive_iff t ht j).mp h)) (p.nn t ht j)
      have diff : j ≠ i := by rintro rfl; exact neg.not_gt pos
      have empty : (∏ k ∈ Finset.univ.erase i, (x t k) ^ (-h k)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨diff,Finset.mem_univ j⟩)
          (by rw [zero, Real.zero_rpow (neg_pos.mpr neg).ne'])
      change Real.exp _ * _ ≤ (x t i) ^ (h i)
      rw [empty,mul_zero]
      exact Real.rpow_nonneg (p.nn t ht i) _
    exact ⟨fun _ t hs st _ => all t (hs.trans st),(eventually_ge_atTop 0).mono all⟩

theorem forward (pos : 0 < h i) (others : ∀ j, i ≠ j → h j ≤ 0)
    (delta : 0 < offset r h) (residual : ∀ k, k ≠ i → 0 ≤ column B h k)
    (mem : x 0 ∈ region h i (threshold B r h i R)) :
    ∀ t ≥ 0, x t ∈ region h i (threshold B r h i R) :=
  fun t ht => (p.entry pos others delta residual
    (guard_of_mem pos others (p.nn 0 le_rfl i) mem)).1 0 t le_rfl ht mem

end Path

/-- The original compact LV flow has exactly the regularity used above. -/
theorem path_of_model {U : State}
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (bound : ∀ j, U j ≤ R) (z : CompactBoxFlow.Box U) :
    Path B r R (fun t => (model.flow t z).val) where
  continuous := continuous_subtype_val.comp (model.continuous.comp (continuous_id.prodMk continuous_const))
  nn := fun t _ j => (model.flow t z).property.1 j
  upper := fun t _ j => ((model.flow t z).property.2 j).trans (bound j)
  ode := fun t ht j => hasDerivAt_pi.mp (model.deriv z t ht) j

/-- On the actual box the barrier is closed, forward invariant, and
absorbs every trajectory starting on a compatible support. -/
theorem model_wall {U : State}
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (bound : ∀ j, U j ≤ R) (pos : 0 < h i) (others : ∀ j, i ≠ j → h j ≤ 0)
    (delta : 0 < offset r h) (residual : ∀ k, k ≠ i → 0 ≤ column B h k) :
    let K := {z : CompactBoxFlow.Box U | z.val ∈ region h i (threshold B r h i R)}
    IsClosed K ∧ (∀ t ≥ 0, MapsTo (model.flow t) K K) ∧
      (∀ z ∈ K, Guard h i z.val) ∧
      ∀ z : CompactBoxFlow.Box U, Guard h i z.val → ∀ᶠ t in atTop, model.flow t z ∈ K := by
  refine ⟨(closed pos others _).preimage continuous_subtype_val,?_,?_,?_⟩
  · intro t ht z hz
    have initial : (model.flow 0 z).val ∈ region h i (threshold B r h i R) := by
      rw [model.zero]
      exact hz
    exact (path_of_model model bound z).forward pos others delta residual initial t ht
  · intro z hz
    exact guard_of_mem pos others (z.property.1 i) hz
  · intro z guard
    have initial : Guard h i (model.flow 0 z).val := by rwa [model.zero]
    exact ((path_of_model model bound z).entry pos others delta residual initial).2

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``closed, ``region_iff, ``guard_of_mem, ``guard_on_closure, ``excludes_support,
      ``growth_identity, ``score_forces_small, ``growth_lower, ``Path.evolution,
      ``Path.score_entry, ``Path.entry, ``Path.forward, ``path_of_model, ``model_wall] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LogWall
