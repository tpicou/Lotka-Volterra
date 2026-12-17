import Maths.SixSpeciesClassification.Hybrid.CBComparisons
import Maths.SixSpeciesClassification.Hybrid.ExtraBEFaces

/-! Four signed representatives with a C-to-B gain. Normalizing growth
by the magnitude of each negative diagonal entry preserves the signs
and the weighted means for the same populations and weights. -/
namespace Maths.SixSpeciesClassification.Hybrid.ExtraCB.Raw
open Maths.Counterexample
open CondensedFacetTransport (Realizes diagonal)
open CondensedFacetRules (pattern)
open ExtraBE (Parameters rate)
open Joint60Support (Species)
open Joint60Support.Species

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option Elab.async false

inductive Point | p523 | p525 | p1540 | p1542
  deriving DecidableEq

def pointIndex : Point → Fin 2230
  | .p523 => 523
  | .p525 => 525
  | .p1540 => 1540
  | .p1542 => 1542

def key : Point → Coverage.Points.Key
  | .p523 => (0x2cd9b0810,0x5900800)
  | .p525 => (0x6cd9b0810,0x5900800)
  | .p1540 => (0x1ceca9420,0xa028020)
  | .p1542 => (0x5ceca9420,0xa028020)

theorem aligned (pt : Point) : Coverage.Points.representative (pointIndex pt) = key pt := by
  cases pt <;> decide +kernel

def index : Point → Species → Fin 6
  | .p523 | .p525 => ExtraBE.Raw.coords .abdcef
  | .p1540 | .p1542 => ExtraBE.Raw.coords .bacdef

noncomputable section
variable {pt : Point} {Q : Interaction}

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
  a := coef pt Q A D / speed pt Q A
  b := -coef pt Q A E / speed pt Q A
  c := coef pt Q A F / speed pt Q A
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
  u := coef pt Q E F / speed pt Q E
  ha := div_nonneg
    (nonneg h A D (by cases pt <;> decide +kernel)) (speed_pos h A).le
  hb := div_pos
    (neg_pos.mpr ((h (index pt A) (index pt E)).2.2 (by cases pt <;> decide +kernel))) (speed_pos h A)
  hc := div_nonneg
    (nonneg h A F (by cases pt <;> decide +kernel)) (speed_pos h A).le
  hd := div_nonneg
    (nonneg h B F (by cases pt <;> decide +kernel)) (speed_pos h B).le
  he := div_nonneg
    (nonneg h C B (by cases pt <;> decide +kernel)) (speed_pos h C).le
  hf := div_pos
    ((h (index pt C) (index pt E)).2.1 (by cases pt <;> decide +kernel)) (speed_pos h C)
  hg := div_nonneg
    (nonneg h C F (by cases pt <;> decide +kernel)) (speed_pos h C).le
  hh := div_pos
    (neg_pos.mpr ((h (index pt D) (index pt C)).2.2 (by cases pt <;> decide +kernel))) (speed_pos h D)
  hi := div_pos
    (neg_pos.mpr ((h (index pt D) (index pt E)).2.2 (by cases pt <;> decide +kernel))) (speed_pos h D)
  hj := div_nonneg
    (nonneg h E A (by cases pt <;> decide +kernel)) (speed_pos h E).le
  hk := div_pos
    ((h (index pt E) (index pt D)).2.1 (by cases pt <;> decide +kernel)) (speed_pos h E)
  hl := div_nonneg
    (neg_pos.mpr ((h (index pt F) (index pt B)).2.2 (by cases pt <;> decide +kernel))).le
    (speed_pos h F).le
  hm := div_pos
    (neg_pos.mpr ((h (index pt F) (index pt C)).2.2 (by cases pt <;> decide +kernel))) (speed_pos h F)
  hn := div_nonneg
    (nonneg h F D (by cases pt <;> decide +kernel)) (speed_pos h F).le
  ho := div_nonneg
    (nonneg h E B (by cases pt <;> decide +kernel)) (speed_pos h E).le
  hu := div_nonneg
    (nonneg h E F (by cases pt <;> decide +kernel)) (speed_pos h E).le

def t (_h : Realizes (key pt).1 (key pt).2 Q) : ℝ :=
  coef pt Q B C / speed pt Q B

theorem t_pos (h : Realizes (key pt).1 (key pt).2 Q) : 0 < t h :=
  div_pos ((h (index pt B) (index pt C)).2.1 (by cases pt <;> decide +kernel)) (speed_pos h B)

theorem t_nonneg (h : Realizes (key pt).1 (key pt).2 Q) : 0 ≤ t h :=
  (t_pos h).le

theorem e_zero (h : Realizes (key pt).1 (key pt).2 Q) (r : State) :
    (params h r).e = 0 := by
  have z : coef pt Q C B = 0 := (h (index pt C) (index pt B)).1 (by cases pt <;> decide +kernel)
  simp only [params, z, zero_div]

theorem o_zero (h : Realizes (key pt).1 (key pt).2 Q) (r : State) :
    (params h r).o = 0 := by
  have z : coef pt Q E B = 0 := (h (index pt E) (index pt B)).1 (by cases pt <;> decide +kernel)
  simp only [params, z, zero_div]

theorem u_zero (h : Realizes (key pt).1 (key pt).2 Q) (r : State)
    (missing : pattern (key pt).1 (key pt).2 (index pt E) (index pt F) = 0) :
    (params h r).u = 0 := by
  have z : coef pt Q E F = 0 := (h _ _).1 missing
  simp only [params, z, zero_div]

private theorem expansion (pt : Point) (Q : Interaction) (r z : State) (i : Species) :
    perCapita Q r z (index pt i) = r (index pt i) +
      coef pt Q i A * z (index pt A) + coef pt Q i B * z (index pt B) +
      coef pt Q i C * z (index pt C) + coef pt Q i D * z (index pt D) +
      coef pt Q i E * z (index pt E) + coef pt Q i F * z (index pt F) := by
  cases pt <;> simp [perCapita, coef, index, ExtraBE.Raw.coords, Fin.sum_univ_succ] <;> ring

/-- Multiplying each normalized equation by its positive diagonal speed
recovers the exact original growth at an arbitrary population vector. -/
theorem scaled (h : Realizes (key pt).1 (key pt).2 Q) (r z : State) (i : Species) :
    perCapita Q r z (index pt i) =
      speed pt Q i * ExtraCB.growth (params h r) (t h) (fun j => z (index pt j)) i := by
  have diag (a : Species) : coef pt Q a a = -speed pt Q a := (neg_neg _).symm
  have zero (a b : Species)
      (e : pattern (key pt).1 (key pt).2 (index pt a) (index pt b) = 0) :
      coef pt Q a b = 0 := (h _ _).1 e
  rw [expansion]
  cases i
  · have zB := zero A B (by cases pt <;> decide +kernel)
    have zC := zero A C (by cases pt <;> decide +kernel)
    rw [ExtraCB.unchanged _ _ _ (by decide : A ≠ B)]
    simp only [rate, params, diag A, zB, zC, zero_mul, mul_add, mul_sub, ← mul_assoc,
      mul_div_cancel₀ _ (speed_pos h A).ne']
    ring
  · have zA := zero B A (by cases pt <;> decide +kernel)
    have zD := zero B D (by cases pt <;> decide +kernel)
    have zE := zero B E (by cases pt <;> decide +kernel)
    rw [ExtraCB.growth, ite_eq_left rfl]
    simp only [rate, params, t, diag B, zA, zD, zE, zero_mul, mul_add, mul_sub, ← mul_assoc,
      mul_div_cancel₀ _ (speed_pos h B).ne']
    ring
  · have zA := zero C A (by cases pt <;> decide +kernel)
    have zD := zero C D (by cases pt <;> decide +kernel)
    rw [ExtraCB.unchanged _ _ _ (by decide : C ≠ B)]
    simp only [rate, params, diag C, zA, zD, zero_mul, mul_add, mul_sub, ← mul_assoc,
      mul_div_cancel₀ _ (speed_pos h C).ne']
    ring
  · have zA := zero D A (by cases pt <;> decide +kernel)
    have zB := zero D B (by cases pt <;> decide +kernel)
    have zF := zero D F (by cases pt <;> decide +kernel)
    rw [ExtraCB.unchanged _ _ _ (by decide : D ≠ B)]
    simp only [rate, params, diag D, zA, zB, zF, zero_mul, mul_sub, ← mul_assoc,
      mul_div_cancel₀ _ (speed_pos h D).ne']
    ring
  · have zC := zero E C (by cases pt <;> decide +kernel)
    rw [ExtraCB.unchanged _ _ _ (by decide : E ≠ B)]
    simp only [rate, params, diag E, zC, zero_mul, mul_add, mul_sub, ← mul_assoc,
      mul_div_cancel₀ _ (speed_pos h E).ne']
    ring
  · have zA := zero F A (by cases pt <;> decide +kernel)
    have zE := zero F E (by cases pt <;> decide +kernel)
    rw [ExtraCB.unchanged _ _ _ (by decide : F ≠ B)]
    simp only [rate, params, diag F, zA, zE, zero_mul, mul_add, mul_sub, ← mul_assoc,
      mul_div_cancel₀ _ (speed_pos h F).ne']
    ring

open Lean Elab Command in
run_cmd do
  for decl in #[``aligned, ``speed_pos, ``t_pos, ``t_nonneg, ``e_zero, ``o_zero, ``u_zero, ``scaled] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.ExtraCB.Raw
