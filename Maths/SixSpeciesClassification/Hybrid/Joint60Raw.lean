import Maths.SixSpeciesClassification.Hybrid.Joint60Scalar
import Maths.SixSpeciesClassification.CondensedFacetTransport

/-! Bind both eight-row sign tables to the original interaction matrix and
per-capita growth rates. Only scalar equations, signs and means are
rescaled. No assertion about time changes of trajectories is used. -/
namespace Maths.SixSpeciesClassification.Hybrid.Joint60Raw
open Maths.Counterexample
open CondensedFacetTransport (Realizes diagonal)
open CondensedFacetRules (pattern)
open Joint60Support (Species Row total)
open Joint60Support.Species Joint60Support.Row
open Joint60Scalar (Fits Parameters Role rate cell)

set_option maxHeartbeats 6000000

/-- False selects 1781. True selects 869, which interchanges A and B. -/
def key (swap : Bool) : Nat × Nat :=
  if swap then (0x1ceca8420, 0xa028020) else (0x1cdc68910, 0x9028800)

def index (swap : Bool) : Species → Fin 6
  | A => if swap then 1 else 0
  | B => if swap then 0 else 1
  | C => 2
  | D => 3
  | E => 4
  | F => 5

/-- Original zero-based masks of strictly positive populations. -/
def support (swap : Bool) : Row → Nat
  | U => if swap then 22 else 21
  | V => 28
  | R => if swap then 41 else 42
  | S => 43
  | L => 44
  | M => if swap then 46 else 45
  | W => 51
  | N => if swap then 57 else 58

/-- Original zero-based masks of strictly positive growth. -/
def invaders (swap : Bool) : Row → Nat
  | U => 8
  | V => 32
  | R => if swap then 18 else 17
  | S => 16
  | L => 3
  | M => if swap then 17 else 18
  | W => 4
  | N => if swap then 6 else 5

def entry (swap : Bool) (s : Row) (i : Fin 6) : Role :=
  if (support swap s).testBit i.val then .resident
  else if (invaders swap s).testBit i.val then .up else .weak

theorem signs (swap : Bool) (s : Row) (i : Species) :
    entry swap s (index swap i) = cell s i := by
  cases swap <;> cases s <;> cases i <;> decide +kernel

noncomputable section

/-- One common interaction and growth vector. A zero weight leaves that
row unconstrained. No motion among these rows is assumed. -/
structure RawTable (swap : Bool) (Q : Interaction) (r : State) (w : Row → ℝ) (x : Row → State) : Prop where
  nonneg : ∀ s, 0 ≤ w s
  occupied : ∃ s, 0 < w s
  rows : ∀ s, 0 < w s → ∀ i, Fits (x s i) (perCapita Q r (x s) i) (entry swap s i)
  mean : ∀ i, total (fun s => w s * perCapita Q r (x s) i) ≤ 0

variable {swap : Bool} {Q : Interaction} {r : State} {w : Row → ℝ} {x : Row → State}

def coef (swap : Bool) (Q : Interaction) (i j : Species) : ℝ :=
  Q (index swap i) (index swap j)

def speed (swap : Bool) (Q : Interaction) (i : Species) : ℝ := -coef swap Q i i

theorem speed_pos (h : Realizes (key swap).1 (key swap).2 Q) (i : Species) :
    0 < speed swap Q i := neg_pos.mpr (diagonal h (index swap i))

def params (h : Realizes (key swap).1 (key swap).2 Q) (r : State) : Parameters where
  r := fun i => r (index swap i) / speed swap Q i
  a := coef swap Q A D / speed swap Q A
  b := -coef swap Q A E / speed swap Q A
  c := coef swap Q A F / speed swap Q A
  d := coef swap Q B F / speed swap Q B
  e := coef swap Q C B / speed swap Q C
  f := coef swap Q C E / speed swap Q C
  g := coef swap Q C F / speed swap Q C
  h := -coef swap Q D C / speed swap Q D
  i := -coef swap Q D E / speed swap Q D
  j := coef swap Q E A / speed swap Q E
  k := coef swap Q E D / speed swap Q E
  l := -coef swap Q F B / speed swap Q F
  m := -coef swap Q F C / speed swap Q F
  n := coef swap Q F D / speed swap Q F
  ha := div_pos
    ((h (index swap A) (index swap D)).2.1 (by cases swap <;> decide +kernel)) (speed_pos h A)
  hb := div_pos
    (neg_pos.mpr ((h (index swap A) (index swap E)).2.2 (by cases swap <;> decide +kernel))) (speed_pos h A)
  hc := div_pos
    ((h (index swap A) (index swap F)).2.1 (by cases swap <;> decide +kernel)) (speed_pos h A)
  hd := div_pos
    ((h (index swap B) (index swap F)).2.1 (by cases swap <;> decide +kernel)) (speed_pos h B)
  he := by
    apply div_nonneg _ (speed_pos h C).le
    cases swap
    · exact ((h (index false C) (index false B)).2.1 (by decide +kernel)).le
    · exact ((h (index true C) (index true B)).1 (by decide +kernel)).ge
  hf := div_pos
    ((h (index swap C) (index swap E)).2.1 (by cases swap <;> decide +kernel)) (speed_pos h C)
  hg := div_pos
    ((h (index swap C) (index swap F)).2.1 (by cases swap <;> decide +kernel)) (speed_pos h C)
  hh := div_pos
    (neg_pos.mpr ((h (index swap D) (index swap C)).2.2 (by cases swap <;> decide +kernel))) (speed_pos h D)
  hi := div_pos
    (neg_pos.mpr ((h (index swap D) (index swap E)).2.2 (by cases swap <;> decide +kernel))) (speed_pos h D)
  hj := div_pos
    ((h (index swap E) (index swap A)).2.1 (by cases swap <;> decide +kernel)) (speed_pos h E)
  hk := div_pos
    ((h (index swap E) (index swap D)).2.1 (by cases swap <;> decide +kernel)) (speed_pos h E)
  hl := div_pos
    (neg_pos.mpr ((h (index swap F) (index swap B)).2.2 (by cases swap <;> decide +kernel))) (speed_pos h F)
  hm := div_pos
    (neg_pos.mpr ((h (index swap F) (index swap C)).2.2 (by cases swap <;> decide +kernel))) (speed_pos h F)
  hn := div_pos
    ((h (index swap F) (index swap D)).2.1 (by cases swap <;> decide +kernel)) (speed_pos h F)

private theorem expansion (swap : Bool) (Q : Interaction) (r z : State) (i : Species) :
    perCapita Q r z (index swap i) = r (index swap i) +
      coef swap Q i A * z (index swap A) + coef swap Q i B * z (index swap B) +
      coef swap Q i C * z (index swap C) + coef swap Q i D * z (index swap D) +
      coef swap Q i E * z (index swap E) + coef swap Q i F * z (index swap F) := by
  cases swap <;> simp [perCapita, coef, index, Fin.sum_univ_succ] <;> ring

/-- Multiplying the normalized formula by the positive row scale
recovers the original growth rate at every population vector. -/
theorem growth (h : Realizes (key swap).1 (key swap).2 Q) (r z : State) (i : Species) :
    perCapita Q r z (index swap i) =
      speed swap Q i * rate (params h r) (fun j => z (index swap j)) i := by
  have diag (a : Species) : coef swap Q a a = -speed swap Q a := (neg_neg _).symm
  have zero (a b : Species)
      (e : pattern (key swap).1 (key swap).2 (index swap a) (index swap b) = 0) :
      coef swap Q a b = 0 := (h _ _).1 e
  rw [expansion]
  cases i
  · have zB := zero A B (by cases swap <;> decide +kernel)
    have zC := zero A C (by cases swap <;> decide +kernel)
    simp only [rate, params, diag A, zB, zC, zero_mul, mul_add, mul_sub, ← mul_assoc,
      mul_div_cancel₀ _ (speed_pos h A).ne']
    ring
  · have zA := zero B A (by cases swap <;> decide +kernel)
    have zC := zero B C (by cases swap <;> decide +kernel)
    have zD := zero B D (by cases swap <;> decide +kernel)
    have zE := zero B E (by cases swap <;> decide +kernel)
    simp only [rate, params, diag B, zA, zC, zD, zE, zero_mul, mul_add, mul_sub, ← mul_assoc,
      mul_div_cancel₀ _ (speed_pos h B).ne']
    ring
  · have zA := zero C A (by cases swap <;> decide +kernel)
    have zD := zero C D (by cases swap <;> decide +kernel)
    simp only [rate, params, diag C, zA, zD, zero_mul, mul_add, mul_sub, ← mul_assoc,
      mul_div_cancel₀ _ (speed_pos h C).ne']
    ring
  · have zA := zero D A (by cases swap <;> decide +kernel)
    have zB := zero D B (by cases swap <;> decide +kernel)
    have zF := zero D F (by cases swap <;> decide +kernel)
    simp only [rate, params, diag D, zA, zB, zF, zero_mul, mul_sub, ← mul_assoc,
      mul_div_cancel₀ _ (speed_pos h D).ne']
    ring
  · have zB := zero E B (by cases swap <;> decide +kernel)
    have zC := zero E C (by cases swap <;> decide +kernel)
    have zF := zero E F (by cases swap <;> decide +kernel)
    simp only [rate, params, diag E, zB, zC, zF, zero_mul, mul_add, mul_sub, ← mul_assoc,
      mul_div_cancel₀ _ (speed_pos h E).ne']
    ring
  · have zA := zero F A (by cases swap <;> decide +kernel)
    have zE := zero F E (by cases swap <;> decide +kernel)
    simp only [rate, params, diag F, zA, zE, zero_mul, mul_add, mul_sub, ← mul_assoc,
      mul_div_cancel₀ _ (speed_pos h F).ne']
    ring

private theorem fits_of_mul {d y v : ℝ} {role : Role}
    (hd : 0 < d) (h : Fits y (d * v) role) : Fits y v role := by
  cases role with
  | resident => exact ⟨h.1, (mul_eq_zero.mp h.2).resolve_left hd.ne'⟩
  | up =>
    refine ⟨h.1, ?_⟩
    apply lt_of_mul_lt_mul_left _ hd.le
    rw [mul_zero]
    exact h.2
  | weak =>
    refine ⟨h.1, ?_⟩
    apply le_of_mul_le_mul_left _ hd
    rw [mul_zero]
    exact h.2

theorem normalized (h : Realizes (key swap).1 (key swap).2 Q)
    (t : RawTable swap Q r w x) :
    Joint60Scalar.Table (params h r) w (fun s i => x s (index swap i)) where
  nonneg := t.nonneg
  occupied := t.occupied
  rows := by
    intro s hs i
    have f := t.rows s hs (index swap i)
    rw [signs, growth h] at f
    exact fits_of_mul (speed_pos h i) f
  mean := by
    intro i
    apply le_of_mul_le_mul_left _ (speed_pos h i)
    rw [mul_zero]
    refine le_trans ?_ (t.mean (index swap i))
    apply le_of_eq
    simp only [total, growth h]
    ring

theorem excludes (h : Realizes (key swap).1 (key swap).2 Q)
    (t : RawTable swap Q r w x) : False :=
  Joint60Scalar.excludes (normalized h t)

theorem point1781 (h : Realizes 0x1cdc68910 0x9028800 Q)
    (t : RawTable false Q r w x) : False :=
  excludes (swap := false) h t

theorem point869 (h : Realizes 0x1ceca8420 0xa028020 Q)
    (t : RawTable true Q r w x) : False :=
  excludes (swap := true) h t

open Lean Elab Command in
run_cmd do
  for decl in #[``signs, ``speed_pos, ``growth, ``normalized, ``excludes, ``point1781, ``point869] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Joint60Raw
