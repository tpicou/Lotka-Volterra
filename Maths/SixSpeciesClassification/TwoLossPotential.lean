import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! A positive potential for nine single-source comparisons and one
two-source comparison. Slots 0 and 3 are the simultaneous losses, slot 1
is their common target. The bounds below concern only real numbers. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.TwoLoss

/-- The four cyclic vertices have two forward edges each, plus 0 → 3. -/
abbrev E (i j : Fin 4) : Prop :=
  j = i+1 ∨ j = i+2 ∨ (i = 0 ∧ j = 3)

/-- The nine simple cycles and the five possible maximal path pairs.
The ordinary gains are W. The two gains for the joint loss row are β
and γ, in order of sources 0 and 3. Only the five pair bounds need slack. -/
structure Bounds (W : Fin 4 → Fin 4 → ℝ) (β γ : ℝ) : Prop where
  c02 : W 0 2 * W 2 0 ≤ 1
  c03 : W 0 3 * W 3 0 ≤ 1
  c13 : W 1 3 * W 3 1 ≤ 1
  c012 : W 1 2 * W 2 0 * W 0 1 ≤ 1
  c013 : W 1 3 * W 3 0 * W 0 1 ≤ 1
  c023 : W 3 0 * W 0 2 * W 2 3 ≤ 1
  c123 : W 1 2 * W 2 3 * W 3 1 ≤ 1
  c0123 : W 1 2 * W 2 3 * W 3 0 * W 0 1 ≤ 1
  c0312 : W 1 2 * W 2 0 * W 0 3 * W 3 1 ≤ 1
  p120_13 : β * (W 1 2 * W 2 0) + γ * W 1 3 < 1
  p120_123 : β * (W 1 2 * W 2 0) + γ * (W 1 2 * W 2 3) < 1
  p120_1203 : β * (W 1 2 * W 2 0) + γ * (W 1 2 * W 2 0 * W 0 3) < 1
  p130_13 : β * (W 1 3 * W 3 0) + γ * W 1 3 < 1
  p1230_123 : β * (W 1 2 * W 2 3 * W 3 0) + γ * (W 1 2 * W 2 3) < 1

variable {W : Fin 4 → Fin 4 → ℝ} {β γ : ℝ}

/-- The five edges internal to slots 0,2,3. -/
private structure Inside (W : Fin 4 → Fin 4 → ℝ) (x z y : ℝ) : Prop where
  e02 : x * W 0 2 ≤ z
  e03 : x * W 0 3 ≤ y
  e20 : z * W 2 0 ≤ x
  e23 : z * W 2 3 ≤ y
  e30 : y * W 3 0 ≤ x

private theorem trim {x a b : ℝ} (hx : 0 ≤ x) (h : a * b ≤ 1) : x * a * b ≤ x := by
  rw [mul_assoc]
  exact mul_le_of_le_one_right hx h

private theorem both {x y a z : ℝ} (hx : x * a ≤ z) (hy : y * a ≤ z) :
    max x y * a ≤ z := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

/-- Extend arbitrary lower bounds on the three internal vertices by
taking the maxima of simple paths. The three internal cycles are
nonexpanding, so extending any of these paths is harmless. -/
private theorem close (h : Bounds W β γ)
    (nn : ∀ i j, E i j → 0 ≤ W i j) (u d e : ℝ) (hu : 0 ≤ u) (hd : 0 ≤ d) (he : 0 ≤ e) :
    let v := max e (max (d * W 2 3) (u * W 0 2 * W 2 3))
    let x := max u (max (d * W 2 0) (v * W 3 0))
    Inside W x (max d (x * W 0 2)) (max v (x * W 0 3)) := by
  intro v x
  have xv : 0 ≤ x := hu.trans (le_max_left _ _)
  have vv : 0 ≤ v := he.trans (le_max_left _ _)
  have f : d * W 2 0 ≤ x := (le_max_left _ _).trans (le_max_right _ _)
  have g : d * W 2 3 ≤ v := (le_max_left _ _).trans (le_max_right _ _)
  have k : v * W 3 0 ≤ x := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨le_max_right _ _,le_max_right _ _,both f (trim xv h.c02),?_,both k (trim xv h.c03)⟩
  refine le_trans ?_ (le_max_left v _)
  apply both g
  rw [mul_assoc]
  refine both ?_ (both ?_ ?_)
  · rw [← mul_assoc]
    exact (le_max_right _ _).trans (le_max_right _ _)
  · rw [← mul_assoc]
    have c : W 2 0 * W 0 2 ≤ 1 := by rw [mul_comm]; exact h.c02
    exact (mul_le_mul_of_nonneg_right (trim hd c) (nn 2 3 (by decide))).trans g
  · apply trim vv
    rw [← mul_assoc]
    exact h.c023

/-- A normalized nonnegative vector for the nine ordinary comparisons.
The last comparison uses both losses simultaneously. -/
private structure Feasible (W : Fin 4 → Fin 4 → ℝ) (β γ x z y : ℝ) : Prop where
  inside : Inside W x z y
  e01 : x * W 0 1 ≤ 1
  e12 : W 1 2 ≤ z
  e13 : W 1 3 ≤ y
  e31 : y * W 3 1 ≤ 1
  pair : β * x + γ * y < 1

private theorem initial (h : Bounds W β γ) (nn : ∀ i j, E i j → 0 ≤ W i j) :
    ∃ x z y, 0 ≤ x ∧ 0 ≤ z ∧ 0 ≤ y ∧ Feasible W β γ x z y := by
  let v := max (W 1 3) (W 1 2 * W 2 3)
  let x := max (W 1 2 * W 2 0) (v * W 3 0)
  let z := max (W 1 2) (x * W 0 2)
  let y := max v (x * W 0 3)
  have d := nn 1 2 (by decide)
  have e := nn 1 3 (by decide)
  have g := mul_nonneg d (nn 2 3 (by decide))
  have xx := mul_nonneg d (nn 2 0 (by decide))
  have hv : 0 ≤ v := e.trans (le_max_left _ _)
  have hx : 0 ≤ x := xx.trans (le_max_left _ _)
  have hz : 0 ≤ z := d.trans (le_max_left _ _)
  have hy : 0 ≤ y := hv.trans (le_max_left _ _)
  have interior : Inside W x z y := by
    have b := close h nn 0 _ _ le_rfl d e
    simp only [zero_mul,max_eq_left g] at b
    change Inside W (max 0 x) (max (W 1 2) (max 0 x * W 0 2)) (max v (max 0 x * W 0 3)) at b
    rw [max_eq_right hx] at b
    exact b
  have e01 : x * W 0 1 ≤ 1 := by
    refine both h.c012 ?_
    rw [mul_assoc]
    apply both
    · rw [← mul_assoc]; exact h.c013
    · rw [← mul_assoc]; exact h.c0123
  suffices endings : y * W 3 1 ≤ 1 ∧ β * x + γ * y < 1 from
    ⟨x,z,y,hx,hz,hy,interior,e01,le_max_left _ _,
      (le_max_left _ _).trans (le_max_left _ _),endings.1,endings.2⟩
  have ret : v * W 3 1 ≤ 1 := both h.c13 h.c123
  rcases le_total (v * W 3 0) (W 1 2 * W 2 0) with first | second
  · have from2 : x = W 1 2 * W 2 0 := max_eq_left first
    unfold y
    rw [from2]
    refine ⟨both ret h.c0312,?_⟩
    rcases le_total v (W 1 2 * W 2 0 * W 0 3) with h₁ | h₁
    · rw [max_eq_right h₁]
      exact h.p120_1203
    rw [max_eq_left h₁]
    unfold v
    rcases le_total (W 1 3) (W 1 2 * W 2 3) with h₂ | h₂
    · rw [max_eq_right h₂]
      exact h.p120_123
    · rw [max_eq_left h₂]
      exact h.p120_13
  · have from3 : x = v * W 3 0 := max_eq_right second
    have stop : y = v := by
      unfold y
      have c : W 3 0 * W 0 3 ≤ 1 := by rw [mul_comm]; exact h.c03
      rw [from3,max_eq_left (trim hv c)]
    rw [stop,from3]
    refine ⟨ret,?_⟩
    unfold v
    rcases le_total (W 1 3) (W 1 2 * W 2 3) with h₂ | h₂
    · rw [max_eq_right h₂]
      exact h.p1230_123
    · rw [max_eq_left h₂]
      exact h.p130_13

private theorem small {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (slack : d < 1) :
    ∃ t : ℝ, 0 < t ∧ t * a ≤ 1 ∧ t * b ≤ 1 ∧ d + t * c < 1 := by
  have tot : 0 < a+b+c+1 := by linarith only [ha,hb,hc]
  obtain ⟨t,ht,lt⟩ := exists_between (div_pos (sub_pos.mpr slack) tot)
  have tight := (lt_div_iff₀ tot).mp lt
  simp only [mul_add,mul_one] at tight
  have ta := mul_nonneg ht.le ha
  have tb := mul_nonneg ht.le hb
  have tc := mul_nonneg ht.le hc
  refine ⟨t,ht,?_,?_,?_⟩ <;> linarith only [tight,ht,ta,tb,tc,hd]

private theorem extend_edge {x y u v a t : ℝ} (ht : 0 ≤ t) (hx : x * a ≤ y)
    (hu : u * a ≤ v) : max x (t*u) * a ≤ max y (t*v) := by
  refine both (hx.trans (le_max_left _ _)) ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hu ht).trans (le_max_right _ _)

/-- Preserve the inside inequalities by taking a coordinatewise maximum.
A strictly positive inner vector can be scaled down until both return
edges and the strict pair constraint are satisfied. -/
private theorem perturb (h : Bounds W β γ) (nn : ∀ i j, E i j → 0 ≤ W i j)
    (hb : 0 ≤ β) (hg : 0 ≤ γ) :
    ∃ x z y, 0 < x ∧ 0 < z ∧ 0 < y ∧ Feasible W β γ x z y := by
  obtain ⟨x,z,y,hx,_,hy,base⟩ := initial h nn
  let v := max 1 (max (1 * W 2 3) (1 * W 0 2 * W 2 3))
  let X := max 1 (max (1 * W 2 0) (v * W 3 0))
  let Z := max 1 (X * W 0 2)
  let Y := max v (X * W 0 3)
  have hX : 0 < X := zero_lt_one.trans_le (le_max_left _ _)
  have hZ : 0 < Z := zero_lt_one.trans_le (le_max_left _ _)
  have hY : 0 < Y := zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have aux : Inside W X Z Y := close h nn 1 1 1 zero_le_one zero_le_one zero_le_one
  have pos := add_nonneg (mul_nonneg hb hX.le) (mul_nonneg hg hY.le)
  have old := add_nonneg (mul_nonneg hb hx) (mul_nonneg hg hy)
  obtain ⟨t,ht,ta,tb,tc⟩ := small (mul_nonneg hX.le (nn 0 1 (by decide)))
    (mul_nonneg hY.le (nn 3 1 (by decide))) pos old base.pair
  refine ⟨max x (t*X),max z (t*Z),max y (t*Y),
    (mul_pos ht hX).trans_le (le_max_right _ _),(mul_pos ht hZ).trans_le (le_max_right _ _),
    (mul_pos ht hY).trans_le (le_max_right _ _),
    ⟨extend_edge ht.le base.inside.e02 aux.e02,extend_edge ht.le base.inside.e03 aux.e03,
      extend_edge ht.le base.inside.e20 aux.e20,extend_edge ht.le base.inside.e23 aux.e23,
      extend_edge ht.le base.inside.e30 aux.e30⟩,
    both base.e01 ?_,base.e12.trans (le_max_left _ _),base.e13.trans (le_max_left _ _),
    both base.e31 ?_,?_⟩
  · rwa [mul_assoc]
  · rwa [mul_assoc]
  have bound {r R : ℝ} (hr : 0 ≤ r) (hR : 0 < R) : max r (t*R) ≤ r+t*R :=
    max_le (le_add_of_nonneg_right (mul_pos ht hR).le) (le_add_of_nonneg_left hr)
  refine lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left (bound hx hX) hb)
    (mul_le_mul_of_nonneg_left (bound hy hY) hg)) ?_
  rw [mul_add β,mul_add γ,mul_left_comm β t X,mul_left_comm γ t Y]
  rw [mul_add t] at tc
  linarith only [tc]

private noncomputable def vector (x z y : ℝ) (i : Fin 4) : ℝ :=
  if i = 0 then x else if i = 1 then 1 else if i = 2 then z else y

set_option maxHeartbeats 1000000 in
private theorem Feasible.edges {x z y : ℝ} (h : Feasible W β γ x z y) :
    ∀ i j, E i j → vector x z y i * W i j ≤ vector x z y j := by
  intro i j
  have d : vector x z y 1 * W 1 2 ≤ vector x z y 2 := by
    change 1 * W 1 2 ≤ z
    rw [one_mul]
    exact h.e12
  have e : vector x z y 1 * W 1 3 ≤ vector x z y 3 := by
    change 1 * W 1 3 ≤ y
    rw [one_mul]
    exact h.e13
  fin_cases i <;> fin_cases j <;> intro he
  all_goals first
    | exact absurd he (by decide)
    | exact h.e01
    | exact h.inside.e02
    | exact h.inside.e03
    | exact d
    | exact e
    | exact h.inside.e20
    | exact h.inside.e23
    | exact h.inside.e30
    | exact h.e31

/-- The normalized potential before perturbation. Some entries can be zero
if gains vanish on a path from slot 1. -/
theorem nonnegative_potential (h : Bounds W β γ) (nn : ∀ i j, E i j → 0 ≤ W i j) :
    ∃ p : Fin 4 → ℝ, (∀ i, 0 ≤ p i) ∧ p 1 = 1 ∧
      (∀ i j, E i j → p i * W i j ≤ p j) ∧ β * p 0 + γ * p 3 < p 1 := by
  obtain ⟨x,z,y,hx,hz,hy,f⟩ := initial h nn
  refine ⟨vector x z y,?_,rfl,f.edges,f.pair⟩
  intro i
  fin_cases i
  · exact hx
  · exact zero_le_one
  · exact hz
  · exact hy

/-- A single strictly positive potential works for every ordinary edge and
for the joint row, even when the gains have zeros or ordinary cycles tie. -/
theorem positive_potential (h : Bounds W β γ) (nn : ∀ i j, E i j → 0 ≤ W i j)
    (hb : 0 ≤ β) (hg : 0 ≤ γ) :
    ∃ p : Fin 4 → ℝ, (∀ i, 0 < p i) ∧ p 1 = 1 ∧
      (∀ i j, E i j → p i * W i j ≤ p j) ∧ β * p 0 + γ * p 3 < p 1 := by
  obtain ⟨x,z,y,hx,hz,hy,f⟩ := perturb h nn hb hg
  refine ⟨vector x z y,?_,rfl,f.edges,f.pair⟩
  intro i
  fin_cases i
  · exact hx
  · exact zero_lt_one
  · exact hz
  · exact hy

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``nonnegative_potential, ``positive_potential] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.CondensedReturns.TwoLoss
