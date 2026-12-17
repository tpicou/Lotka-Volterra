import Maths.SixSpeciesClassification.Hybrid.Joint60Support

/-! The seven-support occupation law with a positive A to D interaction.
Only rows of strictly positive mass have population and sign restrictions.
The intrinsic rates can be arbitrary and the B to C interaction may be zero.
The normalization of total mass is unnecessary for the argument. -/
namespace Maths.SixSpeciesClassification.Hybrid.AD
open Joint60Support (Species)
open Joint60Support.Species

set_option maxHeartbeats 4000000
noncomputable section

structure Parameters where
  r : Species → ℝ
  b : ℝ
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
  o : ℝ
  p : ℝ
  hb : 0 < b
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
  ho : 0 < o
  hp : 0 < p

def rate (p : Parameters) (x : Species → ℝ) : Species → ℝ
  | A => p.r A - x A - p.b * x E
  | B => p.r B - x B + p.d * x F
  | C => p.r C + p.e * x B - x C + p.f * x E + p.g * x F
  | D => p.r D + p.p * x A - p.h * x C - x D - p.i * x E
  | E => p.r E + p.j * x A + p.k * x D + p.o * x B - x E
  | F => p.r F - p.l * x B - p.m * x C + p.n * x D - x F

inductive Row | U | V | R | S | L | H | J
  deriving DecidableEq

open Row

inductive Role | resident | up | weak | absent
  deriving DecidableEq

def Fits (x g : ℝ) : Role → Prop
  | .resident => 0 < x ∧ g = 0
  | .up => x = 0 ∧ 0 < g
  | .weak => x = 0 ∧ g ≤ 0
  | .absent => x = 0

def cell : Row → Species → Role
  | U, D | V, F | R, A | R, E | S, E | L, A | L, B | H, C | J, A => .up
  | U, B | U, F | V, A | V, B | R, C | L, E | H, D => .weak
  | H, A | S, C | J, D => .absent
  | _, _ => .resident

def total (z : Row → ℝ) : ℝ :=
  z U + z V + z R + z S + z L + z H + z J

structure Table (p : Parameters) (w : Row → ℝ) (x : Row → Species → ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ w s
  occupied : ∃ s, 0 < w s
  rows : ∀ s, 0 < w s → ∀ i, Fits (x s i) (rate p (x s) i) (cell s i)
  mean : ∀ i, total (fun s => w s * rate p (x s) i) ≤ 0

def adjusted (w : Row → ℝ) : ℝ := w L - w S

variable {p : Parameters} {w : Row → ℝ} {x : Row → Species → ℝ}
namespace Table

theorem resident (t : Table p w x) {s : Row} (hs : 0 < w s) (i : Species)
    (h : cell s i = .resident) : 0 < x s i ∧ rate p (x s) i = 0 := by
  have q := t.rows s hs i
  rw [h] at q
  exact q

theorem absent (t : Table p w x) {s : Row} (hs : 0 < w s) (i : Species)
    (h : cell s i ≠ .resident) : x s i = 0 := by
  have q := t.rows s hs i
  cases eq : cell s i with
  | resident => exact (h eq).elim
  | up => rw [eq] at q; exact q.1
  | weak => rw [eq] at q; exact q.1
  | absent => rw [eq] at q; exact q

theorem nonnegative (t : Table p w x) {s : Row} (hs : 0 < w s) (i : Species) :
    0 ≤ x s i := by
  by_cases h : cell s i = .resident
  · exact (t.resident hs i h).1.le
  · exact (t.absent hs i h).ge

theorem gain (t : Table p w x) {s : Row} (hs : 0 < w s) (i : Species)
    (h : cell s i = .up) : 0 < rate p (x s) i := by
  have q := t.rows s hs i
  rw [h] at q
  exact q.2

theorem weak (t : Table p w x) {s : Row} (hs : 0 < w s) (i : Species)
    (h : cell s i = .weak) : rate p (x s) i ≤ 0 := by
  have q := t.rows s hs i
  rw [h] at q
  exact q.2

theorem weighted (t : Table p w x) (s : Row) {a b : ℝ} (h : 0 < w s → a ≤ b) :
    w s * a ≤ w s * b := by
  rcases (t.nonneg s).eq_or_lt with z | hs
  · rw [← z, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h hs) hs.le

theorem pair_strict (t : Table p w x) {s r : Row} {a b c d : ℝ}
    (pos : 0 < w s + w r) (left : 0 < w s → a < b) (right : 0 < w r → c < d) :
    w s * a + w r * c < w s * b + w r * d := by
  rcases (t.nonneg s).eq_or_lt with z | hs
  · rw [← z, zero_mul, zero_mul, zero_add, zero_add]
    rw [← z, zero_add] at pos
    exact mul_lt_mul_of_pos_left (right pos) pos
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (left hs) hs)
      (t.weighted r fun hr => (right hr).le)

theorem trim (t : Table p w x) (i : Species) :
    total (fun s => if cell s i = .resident then 0 else w s * rate p (x s) i) ≤ 0 := by
  have eq : (fun s => if cell s i = .resident then (0 : ℝ) else w s * rate p (x s) i) =
      fun s => w s * rate p (x s) i := by
    funext s
    split
    · rename_i h
      rcases (t.nonneg s).eq_or_lt with z | hs
      · rw [← z, zero_mul]
      · rw [(t.resident hs i h).2, mul_zero]
    · rfl
  rw [eq]
  exact t.mean i

theorem keep (t : Table p w x) (s : Row) (i : Species) (h : cell s i = .up) :
    0 ≤ w s * rate p (x s) i := by
  rcases (t.nonneg s).eq_or_lt with z | hs
  · rw [← z, zero_mul]
  · exact (mul_pos hs (t.gain hs i h)).le

theorem massA (t : Table p w x) :
    w L * rate p (x L) A + w R * rate p (x R) A + w J * rate p (x J) A ≤
      w V * (-rate p (x V) A) + w H * (-rate p (x H) A) := by
  have a := t.trim A
  simp [total, cell] at a
  linarith only [a]

theorem massC (t : Table p w x) :
    w H * rate p (x H) C ≤
      w R * (-rate p (x R) C) + w S * (-rate p (x S) C) := by
  have c := t.trim C
  simp [total, cell] at c
  linarith only [c]

theorem massD (t : Table p w x) :
    w U * rate p (x U) D ≤ w H * (-rate p (x H) D) + w J * (-rate p (x J) D) := by
  have d := t.trim D
  simp [total, cell] at d
  linarith only [d]

theorem massE (t : Table p w x) :
    w R * rate p (x R) E + w S * rate p (x S) E ≤ w L * (-rate p (x L) E) := by
  have e := t.trim E
  simp [total, cell] at e
  linarith only [e]

theorem massF (t : Table p w x) :
    w V * rate p (x V) F ≤ w U * (-rate p (x U) F) := by
  have f := t.trim F
  simp [total, cell] at f
  linarith only [f]

theorem vanish (t : Table p w x) (s : Row) (i : Species) (h : cell s i = .up)
    (q : w s * rate p (x s) i ≤ 0) : w s = 0 := by
  rcases (t.nonneg s).eq_or_lt with z | hs
  · exact z.symm
  · exact ((mul_pos hs (t.gain hs i h)).not_ge q).elim

/-- If U had no mass the F, B, E, C and A means would remove every other row. -/
theorem posU (t : Table p w x) : 0 < w U := by
  refine (t.nonneg U).lt_of_ne ?_
  intro zu
  have zv : w V = 0 := by
    apply t.vanish V F rfl
    simpa [← zu] using t.massF
  have b := t.trim B
  simp [total, cell, ← zu, zv] at b
  have zl := t.vanish L B rfl b
  have e := t.massE
  rw [zl, zero_mul] at e
  have zr := t.vanish R E rfl (by linarith only [e, t.keep S E rfl])
  have zs := t.vanish S E rfl (by linarith only [e, t.keep R E rfl])
  have c := t.massC
  rw [zr, zs, zero_mul, zero_mul, zero_add] at c
  have zh := t.vanish H C rfl c
  have a := t.massA
  simp [zv, zr, zl, zh] at a
  have zj := t.vanish J A rfl a
  obtain ⟨s, hs⟩ := t.occupied
  cases s <;> linarith only [hs, zu, zv, zr, zs, zl, zh, zj]

theorem eqCU (t : Table p w x) :
    p.r C - x U C + p.f * x U E = 0 := by
  simpa [rate, t.absent t.posU B (by decide), t.absent t.posU F (by decide)]
    using (t.resident t.posU C rfl).2

theorem eqAU (t : Table p w x) :
    p.r A - x U A - p.b * x U E = 0 :=
  (t.resident t.posU A rfl).2

end Table

open Lean Elab Command in
run_cmd do
  for decl in #[``Table.resident, ``Table.absent, ``Table.nonnegative, ``Table.gain, ``Table.weak, ``Table.weighted, ``Table.pair_strict, ``Table.trim, ``Table.keep, ``Table.massA, ``Table.massC, ``Table.massD, ``Table.massE, ``Table.massF, ``Table.vanish, ``Table.posU, ``Table.eqCU, ``Table.eqAU] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.AD
