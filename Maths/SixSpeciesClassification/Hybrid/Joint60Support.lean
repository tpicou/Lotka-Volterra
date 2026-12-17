import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! Occupancy and the five scalar mass comparisons for points 1781 and 869.
S is the second member of the pair R,R'. Growth at a row of mass zero
is arbitrary. Only the signs used in the argument are requested. -/
namespace Maths.SixSpeciesClassification.Hybrid.Joint60Support

set_option maxHeartbeats 4000000

inductive Row | U | V | R | S | L | M | W | N
  deriving DecidableEq

inductive Species | A | B | C | D | E | F
  deriving DecidableEq

open Row Species
noncomputable section

/-- Select one strictly positive rate from each occupied row. -/
def gain : Row → Species
  | U => D
  | V => F
  | R | S | M => E
  | L | N => A
  | W => C

/-- The only possible negative entry outside column B. -/
def loss : Row → Option Species
  | U => some F
  | V => some A
  | R | S => some C
  | L => some E
  | W => some D
  | M | N => none

def total (x : Row → ℝ) : ℝ :=
  x U + x V + x R + x S + x L + x M + x W + x N

/-- Weakening the eight sign rows to the entries needed for closure.
In particular column B is unused and the possible losses can tie at zero. -/
structure Law (w : Row → ℝ) (g : Row → Species → ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ w s
  occupied : ∃ s, 0 < w s
  rise : ∀ s, 0 < w s → 0 < g s (gain s)
  safe : ∀ s, 0 < w s → ∀ i, i ≠ B → loss s ≠ some i → 0 ≤ g s i
  mean : ∀ i, i ≠ B → total (fun s => w s * g s i) ≤ 0

def pairMass (w : Row → ℝ) : ℝ := w R + w S

def average (w x : Row → ℝ) : ℝ :=
  (w R * x R + w S * x S) / pairMass w

variable {w : Row → ℝ} {g : Row → Species → ℝ}

theorem pair_mul (hp : 0 < pairMass w) (x : Row → ℝ) :
    pairMass w * average w x = w R * x R + w S * x S :=
  mul_div_cancel₀ _ hp.ne'

theorem average_nonneg (hw : ∀ s, 0 ≤ w s) (hp : 0 < pairMass w)
    {x : Row → ℝ} (f : ∀ s, s = R ∨ s = S → 0 < w s → 0 ≤ x s) :
    0 ≤ average w x := by
  have atRow (s : Row) (hs : s = R ∨ s = S) : 0 ≤ w s * x s := by
    rcases (hw s).eq_or_lt with z | h
    · rw [← z, zero_mul]
    · exact mul_nonneg h.le (f s hs h)
  exact div_nonneg (add_nonneg (atRow R (.inl rfl)) (atRow S (.inr rfl))) hp.le

/-- An affine identity at occupied members of the pair passes to the
conditional average, even when only one member carries positive mass. -/
theorem average_affine (hw : ∀ s, 0 ≤ w s) (hp : 0 < pairMass w)
    {x y z : Row → ℝ} {a b c : ℝ}
    (f : ∀ s, s = R ∨ s = S → 0 < w s → z s = a + b * x s + c * y s) :
    average w z = a + b * average w x + c * average w y := by
  have atRow (s : Row) (hs : s = R ∨ s = S) :
      w s * z s = w s * (a + b * x s + c * y s) := by
    rcases (hw s).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · rw [f s hs h]
  apply mul_left_cancel₀ hp.ne'
  calc
    _ = w R * z R + w S * z S := pair_mul hp z
    _ = pairMass w * a + b * (w R * x R + w S * x S) + c * (w R * y R + w S * y S) := by
      rw [atRow R (.inl rfl), atRow S (.inr rfl), pairMass]
      ring
    _ = _ := by
      rw [← pair_mul hp x, ← pair_mul hp y]
      ring

structure Bounds (w : Row → ℝ) (g : Row → Species → ℝ) : Prop where
  posU : 0 < w U
  posV : 0 < w V
  posW : 0 < w W
  posL : 0 < w L
  posP : 0 < pairMass w
  massA : w L * g L A ≤ w V * (-g V A)
  massC : w W * g W C ≤ pairMass w * (-average w (fun s => g s C))
  massD : w U * g U D ≤ w W * (-g W D)
  massE : pairMass w * average w (fun s => g s E) ≤ w L * (-g L E)
  massF : w V * g V F ≤ w U * (-g U F)

private theorem total_mono {x y : Row → ℝ} (h : ∀ s, x s ≤ y s) : total x ≤ total y := by
  unfold total
  linarith only [h U, h V, h R, h S, h L, h M, h W, h N]

/-- Keep all possible losses and the selected gains. Dropping any other
entry only decreases the mean. This uses no sign at a zero-mass row. -/
theorem Law.trim (law : Law w g) (i : Species) (hi : i ≠ B) :
    total (fun s => if gain s = i ∨ loss s = some i then w s * g s i else 0) ≤ 0 := by
  refine (total_mono ?_).trans (law.mean i hi)
  intro s
  split
  · exact le_rfl
  · rename_i skipRow
    rcases (law.nonneg s).eq_or_lt with z | h
    · rw [← z, zero_mul]
    · exact mul_nonneg h.le (law.safe s h i hi (fun t => skipRow (.inr t)))

/-- Closure of every nonempty law on the eight rows. No case split over
the subsets of occupied rows and no positivity of a prescribed endpoint. -/
theorem Law.bounds (law : Law w g) : Bounds w g := by
  have a := law.trim A (by decide)
  have c := law.trim C (by decide)
  have d := law.trim D (by decide)
  have e := law.trim E (by decide)
  have f := law.trim F (by decide)
  simp [total, gain, loss] at a c d e f
  have lower (s : Row) : 0 ≤ w s * g s (gain s) := by
    rcases (law.nonneg s).eq_or_lt with z | h
    · rw [← z, zero_mul]
    · exact (mul_pos h (law.rise s h)).le
  have vanish (s : Row) (h : w s * g s (gain s) ≤ 0) : w s = 0 := by
    rcases (law.nonneg s).eq_or_lt with z | pos
    · exact z.symm
    · exact ((mul_pos pos (law.rise s pos)).not_ge h).elim
  have nL := lower L
  have nN := lower N
  have nR := lower R
  have nS := lower S
  have nM := lower M
  simp only [gain] at nL nN nR nS nM
  have uv (z : w U = 0) : w V = 0 := by
    apply vanish V
    simpa [gain, z] using f
  have vl (z : w V = 0) : w L = 0 ∧ w N = 0 := by
    have h := a
    rw [z, zero_mul] at h
    constructor
    · apply vanish L
      simp only [gain]
      linarith only [h, nN]
    · apply vanish N
      simp only [gain]
      linarith only [h, nL]
  have lp (z : w L = 0) : w R = 0 ∧ w S = 0 ∧ w M = 0 := by
    have h := e
    rw [z, zero_mul] at h
    refine ⟨vanish R ?_, vanish S ?_, vanish M ?_⟩ <;>
      simp only [gain] <;> linarith only [h, nR, nS, nM]
  have pw (zr : w R = 0) (zs : w S = 0) : w W = 0 := by
    apply vanish W
    simpa [gain, zr, zs] using c
  have wu (z : w W = 0) : w U = 0 := by
    apply vanish U
    simpa [gain, z] using d
  have hu : 0 < w U := by
    rcases (law.nonneg U).eq_or_lt with z | h
    · have zv := uv z.symm
      obtain ⟨zl, zn⟩ := vl zv
      obtain ⟨zr, zs, zm⟩ := lp zl
      have zw := pw zr zs
      obtain ⟨s, hs⟩ := law.occupied
      cases s <;> linarith only [hs, z, zv, zl, zn, zr, zs, zm, zw]
    · exact h
  have hw : 0 < w W := (law.nonneg W).lt_of_ne (fun z => hu.ne' (wu z.symm))
  have hp : 0 < pairMass w := by
    by_contra! bad
    unfold pairMass at bad
    exact hw.ne' (pw (by linarith only [bad, law.nonneg R, law.nonneg S])
      (by linarith only [bad, law.nonneg R, law.nonneg S]))
  have hl : 0 < w L := by
    refine (law.nonneg L).lt_of_ne ?_
    intro z
    obtain ⟨zr, zs, _⟩ := lp z.symm
    exact hw.ne' (pw zr zs)
  have hv : 0 < w V := (law.nonneg V).lt_of_ne (fun z => hl.ne' (vl z.symm).1)
  refine ⟨hu, hv, hw, hl, hp, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [a, nN]
  · rw [mul_neg, pair_mul hp]
    linarith only [c]
  · linarith only [d]
  · rw [pair_mul hp]
    linarith only [e, nM]
  · linarith only [f]

open Lean Elab Command in
run_cmd do
  for decl in #[``pair_mul, ``average_nonneg, ``average_affine, ``Law.trim, ``Law.bounds] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Joint60Support
