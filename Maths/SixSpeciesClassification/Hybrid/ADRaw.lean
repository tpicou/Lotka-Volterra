import Maths.SixSpeciesClassification.Hybrid.ADLaw
import Maths.SixSpeciesClassification.CondensedFacetTransport

/-! Scale each growth row by the magnitude of its own negative diagonal.
All signs, including the possible zero B to C edge, are read from the two
original signed keys. The intrinsic growth vector is arbitrary. -/
namespace Maths.SixSpeciesClassification.Hybrid.AD.Raw
open Maths.Counterexample
open CondensedFacetTransport (Realizes diagonal)
open CondensedFacetRules (pattern)
open Joint60Support (Species)
open Joint60Support.Species Row

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

inductive Point | p1442 | p1743 deriving DecidableEq

def key : Point → Nat × Nat
  | .p1442 => (0x346c18c28,0x240018400)
  | .p1743 => (0x1ea4a8324,0x148000300)

def index : Point → Species → Fin 6
  | .p1442, A => 0
  | .p1442, B => 1
  | .p1442, C => 2
  | .p1442, D => 3
  | .p1442, E => 5
  | .p1442, F => 4
  | .p1743, A => 0
  | .p1743, B => 4
  | .p1743, C => 1
  | .p1743, D => 2
  | .p1743, E => 5
  | .p1743, F => 3

noncomputable section

/-- A raw table uses the original matrix and growth vector. A zero
weight imposes no restrictions on the corresponding state. -/
structure RawTable (pt : Point) (Q : Interaction) (r : State) (w : Row → ℝ) (x : Row → State) : Prop where
  nonneg : ∀ s, 0 ≤ w s
  occupied : ∃ s, 0 < w s
  rows : ∀ s, 0 < w s → ∀ i,
    Fits (x s (index pt i)) (perCapita Q r (x s) (index pt i)) (cell s i)
  mean : ∀ i, total (fun s => w s * perCapita Q r (x s) i) ≤ 0

variable {pt : Point} {Q : Interaction} {r : State} {w : Row → ℝ} {x : Row → State}

def coef (pt : Point) (Q : Interaction) (i j : Species) : ℝ :=
  Q (index pt i) (index pt j)

def speed (pt : Point) (Q : Interaction) (i : Species) : ℝ := -coef pt Q i i

theorem speed_pos (h : Realizes (key pt).1 (key pt).2 Q) (i : Species) :
    0 < speed pt Q i := neg_pos.mpr (diagonal h (index pt i))

private theorem nonneg (h : Realizes (key pt).1 (key pt).2 Q) (i j : Species)
    (bits : pattern (key pt).1 (key pt).2 (index pt i) (index pt j) = 0 ∨
      pattern (key pt).1 (key pt).2 (index pt i) (index pt j) = 1) :
    0 ≤ coef pt Q i j := by
  rcases bits with z | pos
  · exact ((h _ _).1 z).ge
  · exact ((h _ _).2.1 pos).le

def params (h : Realizes (key pt).1 (key pt).2 Q) (r : State) : Parameters where
  r := fun i => r (index pt i) / speed pt Q i
  b := -coef pt Q A E / speed pt Q A
  d := coef pt Q B F / speed pt Q B
  e := coef pt Q C B / speed pt Q C
  f := coef pt Q C E / speed pt Q C
  g := coef pt Q C F / speed pt Q C
  h := -coef pt Q D C / speed pt Q D
  i := -coef pt Q D E / speed pt Q D
  j := coef pt Q E A / speed pt Q E
  k := coef pt Q E D / speed pt Q E
  l := -coef pt Q F B / speed pt Q F
  m := -coef pt Q F C / speed pt Q F
  n := coef pt Q F D / speed pt Q F
  o := coef pt Q E B / speed pt Q E
  p := coef pt Q D A / speed pt Q D
  hb := div_pos (neg_pos.mpr ((h (index pt A) (index pt E)).2.2 (by cases pt <;> decide +kernel))) (speed_pos h A)
  hd := div_pos ((h (index pt B) (index pt F)).2.1 (by cases pt <;> decide +kernel)) (speed_pos h B)
  he := div_nonneg (nonneg h C B (by cases pt <;> decide +kernel)) (speed_pos h C).le
  hf := div_pos ((h (index pt C) (index pt E)).2.1 (by cases pt <;> decide +kernel)) (speed_pos h C)
  hg := div_pos ((h (index pt C) (index pt F)).2.1 (by cases pt <;> decide +kernel)) (speed_pos h C)
  hh := div_pos (neg_pos.mpr ((h (index pt D) (index pt C)).2.2 (by cases pt <;> decide +kernel))) (speed_pos h D)
  hi := div_pos (neg_pos.mpr ((h (index pt D) (index pt E)).2.2 (by cases pt <;> decide +kernel))) (speed_pos h D)
  hj := div_pos ((h (index pt E) (index pt A)).2.1 (by cases pt <;> decide +kernel)) (speed_pos h E)
  hk := div_pos ((h (index pt E) (index pt D)).2.1 (by cases pt <;> decide +kernel)) (speed_pos h E)
  hl := div_pos (neg_pos.mpr ((h (index pt F) (index pt B)).2.2 (by cases pt <;> decide +kernel))) (speed_pos h F)
  hm := div_pos (neg_pos.mpr ((h (index pt F) (index pt C)).2.2 (by cases pt <;> decide +kernel))) (speed_pos h F)
  hn := div_pos ((h (index pt F) (index pt D)).2.1 (by cases pt <;> decide +kernel)) (speed_pos h F)
  ho := div_pos ((h (index pt E) (index pt B)).2.1 (by cases pt <;> decide +kernel)) (speed_pos h E)
  hp := div_pos ((h (index pt D) (index pt A)).2.1 (by cases pt <;> decide +kernel)) (speed_pos h D)

private theorem expansion (pt : Point) (Q : Interaction) (r z : State) (i : Species) :
    perCapita Q r z (index pt i) = r (index pt i) +
      coef pt Q i A * z (index pt A) + coef pt Q i B * z (index pt B) +
      coef pt Q i C * z (index pt C) + coef pt Q i D * z (index pt D) +
      coef pt Q i E * z (index pt E) + coef pt Q i F * z (index pt F) := by
  unfold coef
  cases pt <;> simp [perCapita, index, Fin.sum_univ_succ] <;> ring

/-- Multiplying each normalized equation by its positive diagonal speed
recovers the exact original growth at an arbitrary population vector. -/
theorem growth (h : Realizes (key pt).1 (key pt).2 Q) (r z : State) (i : Species) :
    perCapita Q r z (index pt i) =
      speed pt Q i * rate (params h r) (fun j => z (index pt j)) i := by
  have diag (a : Species) : coef pt Q a a = -speed pt Q a := (neg_neg _).symm
  have zero (a b : Species)
      (e : pattern (key pt).1 (key pt).2 (index pt a) (index pt b) = 0) :
      coef pt Q a b = 0 := (h _ _).1 e
  rw [expansion]
  cases i
  · have zB := zero A B (by cases pt <;> decide +kernel)
    have zC := zero A C (by cases pt <;> decide +kernel)
    have zD := zero A D (by cases pt <;> decide +kernel)
    have zF := zero A F (by cases pt <;> decide +kernel)
    simp only [rate, params, diag A, zB, zC, zD, zF, zero_mul, mul_sub, ← mul_assoc,
      mul_div_cancel₀ _ (speed_pos h A).ne']
    ring
  · have zA := zero B A (by cases pt <;> decide +kernel)
    have zC := zero B C (by cases pt <;> decide +kernel)
    have zD := zero B D (by cases pt <;> decide +kernel)
    have zE := zero B E (by cases pt <;> decide +kernel)
    simp only [rate, params, diag B, zA, zC, zD, zE, zero_mul, mul_add, mul_sub, ← mul_assoc,
      mul_div_cancel₀ _ (speed_pos h B).ne']
    ring
  · have zA := zero C A (by cases pt <;> decide +kernel)
    have zD := zero C D (by cases pt <;> decide +kernel)
    simp only [rate, params, diag C, zA, zD, zero_mul, mul_add, mul_sub, ← mul_assoc,
      mul_div_cancel₀ _ (speed_pos h C).ne']
    ring
  · have zB := zero D B (by cases pt <;> decide +kernel)
    have zF := zero D F (by cases pt <;> decide +kernel)
    simp only [rate, params, diag D, zB, zF, zero_mul, mul_add, mul_sub, ← mul_assoc,
      mul_div_cancel₀ _ (speed_pos h D).ne']
    ring
  · have zC := zero E C (by cases pt <;> decide +kernel)
    have zF := zero E F (by cases pt <;> decide +kernel)
    simp only [rate, params, diag E, zC, zF, zero_mul, mul_add, mul_sub, ← mul_assoc,
      mul_div_cancel₀ _ (speed_pos h E).ne']
    ring
  · have zA := zero F A (by cases pt <;> decide +kernel)
    have zE := zero F E (by cases pt <;> decide +kernel)
    simp only [rate, params, diag F, zA, zE, zero_mul, mul_add, mul_sub, ← mul_assoc,
      mul_div_cancel₀ _ (speed_pos h F).ne']
    ring

theorem fits_of_mul {d y v : ℝ} {role : Role}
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
  | absent => exact h

theorem normalized (h : Realizes (key pt).1 (key pt).2 Q)
    (t : RawTable pt Q r w x) :
    AD.Table (params h r) w (fun s i => x s (index pt i)) where
  nonneg := t.nonneg
  occupied := t.occupied
  rows := by
    intro s hs i
    have f := t.rows s hs i
    rw [growth h] at f
    exact fits_of_mul (speed_pos h i) f
  mean := by
    intro i
    apply le_of_mul_le_mul_left _ (speed_pos h i)
    rw [mul_zero]
    refine le_trans ?_ (t.mean (index pt i))
    apply le_of_eq
    simp only [total, growth h]
    ring


open Lean Elab Command in
run_cmd do
  for decl in #[``speed_pos, ``growth, ``fits_of_mul, ``normalized] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.AD.Raw
