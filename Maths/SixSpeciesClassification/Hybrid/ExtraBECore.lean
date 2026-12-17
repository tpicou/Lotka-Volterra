import Maths.SixSpeciesClassification.Hybrid.Joint60Support

/-! The ten-row occupation law for the additional B-to-E interaction at
1798 and 878. Only occupied rows have resident and sign constraints.
At BEF the A and C signs need not be individually determined. -/
namespace Maths.SixSpeciesClassification.Hybrid.ExtraBE
open Joint60Support (Species)
open Joint60Support.Species

set_option maxHeartbeats 4000000
noncomputable section

/-- All weak coefficients are explicit. In particular a and e can
vanish independently and the argument does not require o to be strict. -/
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
  o : ℝ
  u : ℝ
  ha : 0 ≤ a
  hb : 0 < b
  hc : 0 ≤ c
  hd : 0 ≤ d
  he : 0 ≤ e
  hf : 0 < f
  hg : 0 ≤ g
  hh : 0 < h
  hi : 0 < i
  hj : 0 ≤ j
  hk : 0 < k
  hl : 0 ≤ l
  hm : 0 < m
  hn : 0 ≤ n
  ho : 0 ≤ o
  hu : 0 ≤ u

def rate (p : Parameters) (x : Species → ℝ) : Species → ℝ
  | A => p.r A - x A + p.a * x D - p.b * x E + p.c * x F
  | B => p.r B - x B + p.d * x F
  | C => p.r C + p.e * x B - x C + p.f * x E + p.g * x F
  | D => p.r D - p.h * x C - x D - p.i * x E
  | E => p.r E + p.j * x A + p.k * x D + p.o * x B + p.u * x F - x E
  | F => p.r F - p.l * x B - p.m * x C + p.n * x D - x F

inductive Row | U | V | R | S | L | M | W | N | J | W0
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
  | U, D | V, F | R, A | R, E | S, E | L, A | L, B
  | M, B | M, E | W, C | N, A | N, C | J, A | J, D => .up
  | U, B | U, F | V, A | V, B | R, C | S, C | L, E | W, D | W0, D => .weak
  | W0, A | W0, C => .absent
  | _, _ => .resident

def total (z : Row → ℝ) : ℝ :=
  z U + z V + z R + z S + z L + z M + z W + z N + z J + z W0

structure Table (p : Parameters) (w : Row → ℝ) (x : Row → Species → ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ w s
  occupied : ∃ s, 0 < w s
  rows : ∀ s, 0 < w s → ∀ i, Fits (x s i) (rate p (x s) i) (cell s i)
  extra : 0 < w W0 → 0 < rate p (x W0) A ∨ 0 < rate p (x W0) C
  mean : ∀ i, total (fun s => w s * rate p (x s) i) ≤ 0

/-- The S mass is subtracted only if W0 is present. -/
def adjusted (w : Row → ℝ) : ℝ := if 0 < w W0 then w L - w S else w L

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
    w L * rate p (x L) A + w R * rate p (x R) A ≤
      w V * (-rate p (x V) A) + w W0 * (-rate p (x W0) A) := by
  have a := t.trim A
  simp [total, cell] at a
  linarith only [a, t.keep N A rfl, t.keep J A rfl]

theorem massC (t : Table p w x) :
    w W * rate p (x W) C + w W0 * rate p (x W0) C ≤
      w R * (-rate p (x R) C) + w S * (-rate p (x S) C) := by
  have c := t.trim C
  simp [total, cell] at c
  linarith only [c, t.keep N C rfl]

theorem massD (t : Table p w x) :
    w U * rate p (x U) D ≤ w W * (-rate p (x W) D) + w W0 * (-rate p (x W0) D) := by
  have d := t.trim D
  simp [total, cell] at d
  linarith only [d, t.keep J D rfl]

theorem massE (t : Table p w x) :
    w R * rate p (x R) E + w S * rate p (x S) E ≤ w L * (-rate p (x L) E) := by
  have e := t.trim E
  simp [total, cell] at e
  linarith only [e, t.keep M E rfl]

theorem massF (t : Table p w x) :
    w V * rate p (x V) F ≤ w U * (-rate p (x U) F) := by
  have f := t.trim F
  simp [total, cell] at f
  linarith only [f]

private theorem vanish (t : Table p w x) (s : Row) (i : Species) (h : cell s i = .up)
    (q : w s * rate p (x s) i ≤ 0) : w s = 0 := by
  rcases (t.nonneg s).eq_or_lt with z | hs
  · exact z.symm
  · exact ((mul_pos hs (t.gain hs i h)).not_ge q).elim

/-- Before using any population comparison, compensation alone forces U.
Keeping the B column here matters in the W0 branch. -/
theorem posU (t : Table p w x) : 0 < w U := by
  refine (t.nonneg U).lt_of_ne ?_
  intro zu
  have zv : w V = 0 := by
    apply t.vanish V F rfl
    simpa [← zu] using t.massF
  have b := t.trim B
  simp [total, cell, ← zu, zv] at b
  have zl := t.vanish L B rfl (by linarith only [b, t.keep M B rfl])
  have zm := t.vanish M B rfl (by linarith only [b, t.keep L B rfl])
  have e := t.massE
  rw [zl, zero_mul] at e
  have zr := t.vanish R E rfl (by linarith only [e, t.keep S E rfl])
  have zs := t.vanish S E rfl (by linarith only [e, t.keep R E rfl])
  have a := t.trim A
  have c := t.trim C
  simp [total, cell, zv, zr, zl] at a
  simp [total, cell, zr, zs] at c
  have z0 : w W0 = 0 := by
    rcases (t.nonneg W0).eq_or_lt with z | h
    · exact z.symm
    rcases t.extra h with ha | hc
    · linarith only [a, t.keep N A rfl, t.keep J A rfl, mul_pos h ha]
    · linarith only [c, t.keep W C rfl, t.keep N C rfl, mul_pos h hc]
  rw [z0, zero_mul] at a c
  have zw := t.vanish W C rfl (by linarith only [c, t.keep N C rfl])
  have zn := t.vanish N C rfl (by linarith only [c, t.keep W C rfl])
  have zj := t.vanish J A rfl (by linarith only [a, t.keep N A rfl])
  obtain ⟨s, hs⟩ := t.occupied
  cases s <;> linarith only [hs, zu, zv, zr, zs, zl, zm, zw, zn, zj, z0]

theorem posH (t : Table p w x) : 0 < w W + w W0 := by
  by_contra! h
  have a : w W = 0 := by linarith only [h, t.nonneg W, t.nonneg W0]
  have b : w W0 = 0 := by linarith only [h, t.nonneg W, t.nonneg W0]
  have d := t.massD
  rw [a, b, zero_mul, zero_mul, zero_add] at d
  exact (mul_pos t.posU (t.gain t.posU D rfl)).not_ge d

theorem eqCU (t : Table p w x) :
    p.r C - x U C + p.f * x U E = 0 := by
  simpa [rate, t.absent t.posU B (by decide), t.absent t.posU F (by decide)]
    using (t.resident t.posU C rfl).2

theorem eqAU (t : Table p w x) :
    p.r A - x U A - p.b * x U E = 0 := by
  simpa [rate, t.absent t.posU D (by decide), t.absent t.posU F (by decide)]
    using (t.resident t.posU A rfl).2

theorem riseD (t : Table p w x) : 0 < p.r D - p.h * x U C - p.i * x U E := by
  simpa [rate, t.absent t.posU D (by decide)] using t.gain t.posU D rfl

theorem posD (t : Table p w x) : 0 < p.r D := by
  linarith only [t.riseD, mul_pos p.hh (t.resident t.posU C rfl).1,
    mul_pos p.hi (t.resident t.posU E rfl).1]

theorem gapH (t : Table p w x) {s : Row} (mem : s = W ∨ s = W0) (hs : 0 < w s) :
    x U E < x s E := by
  have q := t.weak hs D (by rcases mem with rfl | rfl <;> rfl)
  have zc := t.absent hs C (by rcases mem with rfl | rfl <;> decide)
  have zd := t.absent hs D (by rcases mem with rfl | rfl <;> decide)
  simp [rate, zc, zd] at q
  apply lt_of_mul_lt_mul_left _ p.hi.le
  linarith only [q, t.riseD, mul_pos p.hh (t.resident t.posU C rfl).1]

theorem lowC (t : Table p w x) {s : Row} (mem : s = W ∨ s = W0)
    (hs : 0 < w s) {q : ℝ} (hq : x U E ≤ q) :
    p.f * (x s E - q) < rate p (x s) C := by
  have zc := t.absent hs C (by rcases mem with rfl | rfl <;> decide)
  rw [rate, zc]
  linarith only [t.eqCU, (t.resident t.posU C rfl).1, mul_le_mul_of_nonneg_left hq p.hf.le,
    mul_nonneg p.he (t.nonnegative hs B), mul_nonneg p.hg (t.nonnegative hs F)]

theorem posP (t : Table p w x) : 0 < w R + w S := by
  have rise (s : Row) (mem : s = W ∨ s = W0) (hs : 0 < w s) : 0 < rate p (x s) C :=
    (mul_pos p.hf (sub_pos.mpr (t.gapH mem hs))).trans (t.lowC mem hs le_rfl)
  have h := t.pair_strict t.posH (rise W (.inl rfl)) (rise W0 (.inr rfl))
  by_contra! q
  have zr : w R = 0 := by linarith only [q, t.nonneg R, t.nonneg S]
  have zs : w S = 0 := by linarith only [q, t.nonneg R, t.nonneg S]
  have c := t.massC
  rw [zr, zs, zero_mul, zero_mul] at c
  linarith only [h, c]

theorem posL (t : Table p w x) : 0 < w L := by
  have h := t.pair_strict t.posP (fun hs => t.gain hs E rfl) (fun hs => t.gain hs E rfl)
  refine (t.nonneg L).lt_of_ne ?_
  intro z
  have e := t.massE
  rw [← z, zero_mul] at e
  linarith only [h, e]

end Table

open Lean Elab Command in
run_cmd do
  for decl in #[``Table.posU, ``Table.posH, ``Table.gapH, ``Table.posP, ``Table.posL, ``Table.massA, ``Table.massC, ``Table.massD, ``Table.massE, ``Table.massF] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.ExtraBE
