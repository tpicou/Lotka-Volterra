import Maths.SixSpeciesClassification.Hybrid.ExtraBEScalar
import Maths.SixSpeciesClassification.Hybrid.CoveragePoints

/-! Original parameter coordinates for nineteen signed keys. The normalization
acts separately on the six growth rows. It preserves resident, weak and
strict growth signs and the means for one common set of weights. -/
namespace Maths.SixSpeciesClassification.Hybrid.ExtraBE.Raw
open Maths.Counterexample
open CondensedFacetTransport (Realizes diagonal)
open CondensedFacetRules (pattern)
open Joint60Support (Species)
open Joint60Support.Species Row

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

inductive Point
  | p247
  | p249
  | p287
  | p288
  | p432
  | p433
  | p826
  | p828
  | p846
  | p847
  | p871
  | p878
  | p879
  | p888
  | p901
  | p1783
  | p1798
  | p1799
  | p1810
  deriving DecidableEq

def pointIndex : Point → Fin 2230
  | .p247 => 247
  | .p249 => 249
  | .p287 => 287
  | .p288 => 288
  | .p432 => 432
  | .p433 => 433
  | .p826 => 826
  | .p828 => 828
  | .p846 => 846
  | .p847 => 847
  | .p871 => 871
  | .p878 => 878
  | .p879 => 879
  | .p888 => 888
  | .p901 => 901
  | .p1783 => 1783
  | .p1798 => 1798
  | .p1799 => 1799
  | .p1810 => 1810

def key : Point → Coverage.Points.Key
  | .p247 => (0x1cec28420,0xa028020)
  | .p249 => (0x5cec28420,0xa028020)
  | .p287 => (0x1cdc28c10,0x9028800)
  | .p288 => (0x5cdc28c10,0x9028800)
  | .p432 => (0x346c18c20,0x240018400)
  | .p433 => (0x366c18c20,0x240018400)
  | .p826 => (0x2cd930a10,0x5900800)
  | .p828 => (0x6cd930a10,0x5900800)
  | .p846 => (0x1cdd12c20,0xc0412000)
  | .p847 => (0x747d22c10,0x3822000)
  | .p871 => (0x5ceca8420,0xa028020)
  | .p878 => (0x1cdc68c10,0x9028800)
  | .p879 => (0x5cdc68c10,0x9028800)
  | .p888 => (0x366c58c20,0x240018400)
  | .p901 => (0x1ecd12c20,0xc0412000)
  | .p1783 => (0x5cdc68910,0x9028800)
  | .p1798 => (0x1cbc72a10,0x9020a00)
  | .p1799 => (0x5cbc72a10,0x9020a00)
  | .p1810 => (0x2e6c72620,0x240010600)

theorem aligned (pt : Point) : Coverage.Points.representative (pointIndex pt) = key pt := by
  cases pt <;> decide +kernel

/-- Each letter gives the original matrix index of that local species.
The position in this word is the local A,B,C,D,E,F index. -/
inductive Layout
  | bacdef
  | abcdef
  | abcdfe
  | abdcef
  | adcbfe
  | adcbef
  | acbdef
  | acbdfe
  deriving DecidableEq

def layout : Point → Layout
  | .p247 => .bacdef
  | .p249 => .bacdef
  | .p287 => .abcdef
  | .p288 => .abcdef
  | .p432 => .abcdfe
  | .p433 => .abcdfe
  | .p826 => .abdcef
  | .p828 => .abdcef
  | .p846 => .adcbfe
  | .p847 => .adcbef
  | .p871 => .bacdef
  | .p878 => .abcdef
  | .p879 => .abcdef
  | .p888 => .abcdfe
  | .p901 => .adcbfe
  | .p1783 => .abcdef
  | .p1798 => .acbdef
  | .p1799 => .acbdef
  | .p1810 => .acbdfe

def coords : Layout → Species → Fin 6
  | .bacdef, A => 1
  | .bacdef, B => 0
  | .bacdef, C => 2
  | .bacdef, D => 3
  | .bacdef, E => 4
  | .bacdef, F => 5
  | .abcdef, A => 0
  | .abcdef, B => 1
  | .abcdef, C => 2
  | .abcdef, D => 3
  | .abcdef, E => 4
  | .abcdef, F => 5
  | .abcdfe, A => 0
  | .abcdfe, B => 1
  | .abcdfe, C => 2
  | .abcdfe, D => 3
  | .abcdfe, E => 5
  | .abcdfe, F => 4
  | .abdcef, A => 0
  | .abdcef, B => 1
  | .abdcef, C => 3
  | .abdcef, D => 2
  | .abdcef, E => 4
  | .abdcef, F => 5
  | .adcbfe, A => 0
  | .adcbfe, B => 3
  | .adcbfe, C => 2
  | .adcbfe, D => 1
  | .adcbfe, E => 5
  | .adcbfe, F => 4
  | .adcbef, A => 0
  | .adcbef, B => 3
  | .adcbef, C => 2
  | .adcbef, D => 1
  | .adcbef, E => 4
  | .adcbef, F => 5
  | .acbdef, A => 0
  | .acbdef, B => 2
  | .acbdef, C => 1
  | .acbdef, D => 3
  | .acbdef, E => 4
  | .acbdef, F => 5
  | .acbdfe, A => 0
  | .acbdfe, B => 2
  | .acbdfe, C => 1
  | .acbdfe, D => 3
  | .acbdfe, E => 5
  | .acbdfe, F => 4

def index (pt : Point) := coords (layout pt)

noncomputable section

/-- A raw table uses the original matrix and growth vector. A zero
weight imposes no restrictions on the corresponding state. -/
structure RawTable (pt : Point) (Q : Interaction) (r : State) (w : Row → ℝ) (x : Row → State) : Prop where
  nonneg : ∀ s, 0 ≤ w s
  occupied : ∃ s, 0 < w s
  rows : ∀ s, 0 < w s → ∀ i,
    Fits (x s (index pt i)) (perCapita Q r (x s) (index pt i)) (cell s i)
  extra : 0 < w W0 → 0 < perCapita Q r (x W0) (index pt A) ∨
    0 < perCapita Q r (x W0) (index pt C)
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
  unfold coef index
  generalize layout pt = l
  cases l <;> simp [perCapita, coords, Fin.sum_univ_succ] <;> ring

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
    simp only [rate, params, diag A, zB, zC, zero_mul, mul_add, mul_sub, ← mul_assoc,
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
  · have zA := zero D A (by cases pt <;> decide +kernel)
    have zB := zero D B (by cases pt <;> decide +kernel)
    have zF := zero D F (by cases pt <;> decide +kernel)
    simp only [rate, params, diag D, zA, zB, zF, zero_mul, mul_sub, ← mul_assoc,
      mul_div_cancel₀ _ (speed_pos h D).ne']
    ring
  · have zC := zero E C (by cases pt <;> decide +kernel)
    simp only [rate, params, diag E, zC, zero_mul, mul_add, mul_sub, ← mul_assoc,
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

theorem positive (h : Realizes (key pt).1 (key pt).2 Q) (r z : State) (i : Species)
    (pos : 0 < perCapita Q r z (index pt i)) :
    0 < rate (params h r) (fun j => z (index pt j)) i := by
  rw [growth h] at pos
  apply lt_of_mul_lt_mul_left _ (speed_pos h i).le
  rw [mul_zero]
  exact pos

theorem normalized (h : Realizes (key pt).1 (key pt).2 Q)
    (t : RawTable pt Q r w x) :
    ExtraBE.Table (params h r) w (fun s i => x s (index pt i)) where
  nonneg := t.nonneg
  occupied := t.occupied
  rows := by
    intro s hs i
    have f := t.rows s hs i
    rw [growth h] at f
    exact fits_of_mul (speed_pos h i) f
  extra := by
    intro hs
    exact Or.imp (positive h r (x W0) A) (positive h r (x W0) C) (t.extra hs)
  mean := by
    intro i
    apply le_of_mul_le_mul_left _ (speed_pos h i)
    rw [mul_zero]
    refine le_trans ?_ (t.mean (index pt i))
    apply le_of_eq
    simp only [total, growth h]
    ring

theorem excludes (h : Realizes (key pt).1 (key pt).2 Q)
    (t : RawTable pt Q r w x) : False :=
  ExtraBE.excludes (normalized h t)

theorem excludes_at (pt : Point)
    (h : Realizes (Coverage.Points.representative (pointIndex pt)).1
      (Coverage.Points.representative (pointIndex pt)).2 Q)
    (t : RawTable pt Q r w x) : False := by
  rw [aligned pt] at h
  exact excludes h t

open Lean Elab Command in
run_cmd do
  for decl in #[``aligned, ``speed_pos, ``u_zero, ``growth, ``fits_of_mul, ``positive, ``normalized, ``excludes, ``excludes_at] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.ExtraBE.Raw
