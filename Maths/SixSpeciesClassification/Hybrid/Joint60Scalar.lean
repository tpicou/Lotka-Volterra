import Maths.SixSpeciesClassification.Hybrid.Joint60Ratios
import Maths.SixSpeciesClassification.Hybrid.Joint60Support

/-! Exclude the full eight-row scalar relaxation in the common species
order of points 1781 and 869. The test permits arbitrary values on
unoccupied rows. It uses no connection or endpoint assumptions. -/
namespace Maths.SixSpeciesClassification.Hybrid.Joint60Scalar
open Joint60Support Joint60Support.Row Joint60Support.Species

set_option maxHeartbeats 4000000

noncomputable section

/-- Row-normalized coefficients. The B to C gain e may be zero. -/
structure Parameters where
  r : Species → ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  g : ℝ
  h : ℝ
  i : ℝ
  j : ℝ
  k : ℝ
  l : ℝ
  m : ℝ
  n : ℝ
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hd : 0 < d
  he : 0 ≤ e
  hf : 0 < f
  hg : 0 < g
  hh : 0 < h
  hi : 0 < i
  hj : 0 < j
  hk : 0 < k
  hl : 0 < l
  hm : 0 < m
  hn : 0 < n

def rate (p : Parameters) (x : Species → ℝ) : Species → ℝ
  | A => p.r A - x A + p.a * x D - p.b * x E + p.c * x F
  | B => p.r B - x B + p.d * x F
  | C => p.r C + p.e * x B - x C + p.f * x E + p.g * x F
  | D => p.r D - p.h * x C - x D - p.i * x E
  | E => p.r E + p.j * x A + p.k * x D - x E
  | F => p.r F - p.l * x B - p.m * x C + p.n * x D - x F

inductive Role | resident | up | weak
  deriving DecidableEq

/-- The precise sign table. S denotes the row called R' in the note. -/
def cell : Row → Species → Role
  | U, D | V, F | R, A | R, E | S, E | L, A | L, B
  | M, B | M, E | W, C | N, A | N, C => .up
  | U, B | U, F | V, A | V, B | R, C | S, C | L, E | W, D => .weak
  | _, _ => .resident

def Fits (x g : ℝ) : Role → Prop
  | .resident => 0 < x ∧ g = 0
  | .up => x = 0 ∧ 0 < g
  | .weak => x = 0 ∧ g ≤ 0

structure Table (p : Parameters) (w : Row → ℝ) (x : Row → Species → ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ w s
  occupied : ∃ s, 0 < w s
  rows : ∀ s, 0 < w s → ∀ i, Fits (x s i) (rate p (x s) i) (cell s i)
  mean : ∀ i, total (fun s => w s * rate p (x s) i) ≤ 0

variable {p : Parameters} {w : Row → ℝ} {x : Row → Species → ℝ}

private theorem selected (s : Row) : cell s (gain s) = .up := by
  cases s <;> rfl

private theorem protected_entry (s : Row) (i : Species) :
    i ≠ B → loss s ≠ some i → cell s i ≠ .weak := by
  cases s <;> cases i <;> decide

theorem Table.law (t : Table p w x) : Law w (fun s => rate p (x s)) where
  nonneg := t.nonneg
  occupied := t.occupied
  rise := by
    intro s hs
    have h := t.rows s hs (gain s)
    rw [selected] at h
    exact h.2
  safe := by
    intro s hs i hi h
    have f := t.rows s hs i
    cases eq : cell s i with
    | resident => rw [eq] at f; exact f.2.ge
    | up => rw [eq] at f; exact f.2.le
    | weak => exact (protected_entry s i hi h eq).elim
  mean := fun i _ => t.mean i

private theorem resident (t : Table p w x) {s : Row} (hs : 0 < w s) (i : Species)
    (hr : cell s i = .resident) : 0 < x s i ∧ rate p (x s) i = 0 := by
  have h := t.rows s hs i
  rw [hr] at h
  exact h

private theorem absent (t : Table p w x) {s : Row} (hs : 0 < w s) (i : Species)
    (ha : cell s i ≠ .resident) : x s i = 0 := by
  have h := t.rows s hs i
  cases eq : cell s i with
  | resident => exact (ha eq).elim
  | up => rw [eq] at h; exact h.1
  | weak => rw [eq] at h; exact h.1

private theorem nonnegative (t : Table p w x) {s : Row} (hs : 0 < w s) (i : Species) :
    0 ≤ x s i := by
  by_cases h : cell s i = .resident
  · exact (resident t hs i h).1.le
  · exact (absent t hs i h).ge

/-- No nonempty weighted subset of these eight rows has nonpositive growth
means at a single common choice of coefficients, even without requiring
joint zero means or a strictly positive interior equilibrium. -/
theorem excludes (t : Table p w x) : False := by
  have b := t.law.bounds
  have pair (s : Row) (h : s = R ∨ s = S) (hs : 0 < w s) :
      x s D = p.r D ∧
      rate p (x s) C = p.r C + p.e * x s B + p.g * x s F ∧
      rate p (x s) E = p.r E + p.j * x s A + p.k * x s D := by
    have zC := absent t hs C (by rcases h with rfl | rfl <;> decide)
    have zE := absent t hs E (by rcases h with rfl | rfl <;> decide)
    have d := (resident t hs D (by rcases h with rfl | rfl <;> rfl)).2
    simp [rate, zC, zE] at d
    exact ⟨(sub_eq_zero.mp d).symm, by simp [rate, zC, zE], by simp [rate, zE]⟩
  have pD : p.r D - average w (fun s => x s D) = 0 := by
    have h := average_affine t.nonneg b.posP (z := fun s => x s D)
      (x := fun _ => 0) (y := fun _ => 0) (a := p.r D) (b := 0) (c := 0)
      (fun s r hs => by simpa using (pair s r hs).1)
    simp only [zero_mul, add_zero] at h
    exact sub_eq_zero.mpr h.symm
  have pC : average w (fun s => rate p (x s) C) =
      p.r C + p.e * average w (fun s => x s B) + p.g * average w (fun s => x s F) :=
    average_affine t.nonneg b.posP (fun s r hs => (pair s r hs).2.1)
  have pE : average w (fun s => rate p (x s) E) =
      p.r E + p.j * average w (fun s => x s A) + p.k * average w (fun s => x s D) :=
    average_affine t.nonneg b.posP (fun s r hs => (pair s r hs).2.2)
  have nn (i : Species) : 0 ≤ average w (fun s => x s i) :=
    average_nonneg t.nonneg b.posP (fun _ _ hs => nonnegative t hs i)
  have ua := resident t b.posU A rfl
  have uc := resident t b.posU C rfl
  have ue := resident t b.posU E rfl
  have vc := resident t b.posV C rfl
  have vd := resident t b.posV D rfl
  have ve := resident t b.posV E rfl
  have ld := resident t b.posL D rfl
  have lf := resident t b.posL F rfl
  have wb := resident t b.posW B rfl
  have wf := resident t b.posW F rfl
  have zuB := absent t b.posU B (by decide)
  have zuD := absent t b.posU D (by decide)
  have zuF := absent t b.posU F (by decide)
  have zvA := absent t b.posV A (by decide)
  have zvB := absent t b.posV B (by decide)
  have zvF := absent t b.posV F (by decide)
  have zlA := absent t b.posL A (by decide)
  have zlB := absent t b.posL B (by decide)
  have zlE := absent t b.posL E (by decide)
  have zwC := absent t b.posW C (by decide)
  have zwD := absent t b.posW D (by decide)
  refine Joint60Ratios.excludes
    (rA := p.r A) (rC := p.r C) (rD := p.r D) (rE := p.r E) (rF := p.r F)
    (CV := x V C) (EV := x V E) (CL := x L C) (EW := x W E)
    p.ha.le p.hb p.hc.le p.he p.hf p.hg.le p.hh p.hi p.hj.le p.hk p.hl.le p.hm p.hn.le
    ua.1 uc.1 ue.1 vd.1 ld.1.le lf.1 wb.1.le wf.1 (nn A) (nn B) (nn F)
    ?_ ?_ ?_ vd.2 ?_ ?_ ?_ ?_ pD
    ?_ ?_ ?_ pC ?_ ?_ pE ?_ ?_ ?_
    b.posU b.posV b.posW b.posL b.posP b.massA b.massC b.massD b.massE b.massF
  · simpa [rate, zuD, zuF] using ua.2
  · simpa [rate, zuB, zuF] using uc.2
  · simpa [rate, zvB, zvF] using vc.2
  · simpa [rate, zvA] using ve.2
  · simpa [rate, zlE] using ld.2
  · simpa [rate, zlB] using lf.2
  · simpa [rate, zwC, zwD] using wf.2
  · simp [rate, zlA, zlE]
  · simp [rate, zvA, zvF]
  · simp [rate, zwC]
  · simp [rate, zuD]
  · simp [rate, zwC, zwD]
  · simp [rate, zlA, zlE]
  · simp [rate, zvB, zvF]
  · simp [rate, zuB, zuD, zuF]

open Lean Elab Command in
run_cmd do
  for decl in #[``Table.law, ``excludes] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Joint60Scalar
