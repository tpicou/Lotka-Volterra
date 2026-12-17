-- The A rate at H has no sign restriction here. We use its full value in the A mean.
import Maths.SixSpeciesClassification.Hybrid.ADOccupied

/-! R and S have different D populations when A promotes D. Each is
compared with a common lower bound only when its own weight is positive. -/
namespace Maths.SixSpeciesClassification.Hybrid.AD
open Joint60Support (Species)
open Joint60Support.Species Row

set_option maxHeartbeats 4000000
noncomputable section
variable {p : Parameters} {w : Row → ℝ} {x : Row → Species → ℝ}
namespace Table

theorem pairB (t : Table p w x) {s : Row}
    (mem : s = R ∨ s = S) (hs : 0 < w s) : x H B ≤ x s B := by
  have h0 := t.posH
  have b := (t.resident hs B (by rcases mem with rfl | rfl <;> rfl)).2
  have f := (t.resident hs F (by rcases mem with rfl | rfl <;> rfl)).2
  have d := (t.resident hs D (by rcases mem with rfl | rfl <;> rfl)).1
  have b0 := (t.resident h0 B rfl).2
  have f0 := (t.resident h0 F rfl).2
  have zc := t.absent hs C (by rcases mem with rfl | rfl <;> decide)
  simp [rate, zc] at b f
  simp [rate, t.absent h0 C (by decide), t.absent h0 D (by decide)] at b0 f0
  by_contra! bad
  have more : x H F ≤ x s F := by
    linarith only [f, f0, mul_nonneg p.hn.le d.le, mul_le_mul_of_nonneg_left bad.le p.hl.le]
  linarith only [b, b0, bad, mul_le_mul_of_nonneg_left more p.hd.le]

theorem eqEH (t : Table p w x) : p.r E + p.o * x H B - x H E = 0 := by
  simpa [rate, t.absent t.posH A (by decide), t.absent t.posH D (by decide)]
    using (t.resident t.posH E rfl).2

theorem rateEL (t : Table p w x) :
    rate p (x L) E = p.r E + p.k * x L D := by
  simp [rate, t.absent t.posL A (by decide), t.absent t.posL B (by decide),
    t.absent t.posL E (by decide)]

theorem lowR (t : Table p w x) (hr : 0 < w R) :
    p.k * x R D < rate p (x R) E := by
  rw [rate, t.absent hr E (by decide), t.absent hr A (by decide)]
  linarith only [t.eqEH, (t.resident t.posH E rfl).1,
    mul_le_mul_of_nonneg_left (t.pairB (.inl rfl) hr) p.ho.le]

theorem lowS (t : Table p w x) (hs : 0 < w S) :
    p.k * x S D + (-rate p (x L) E) < rate p (x S) E := by
  have a := (t.resident hs A rfl).2
  rw [rate, t.absent hs E (by decide)] at a
  have more : x U A < x S A := by
    linarith only [a, t.eqAU, mul_pos p.hb (t.resident t.posU E rfl).1]
  have eu := (t.resident t.posU E rfl).2
  rw [rate, t.absent t.posU D (by decide), t.absent t.posU B (by decide)] at eu
  rw [t.rateEL, rate, t.absent hs E (by decide)]
  linarith only [t.eqEH, eu, (t.resident t.posH E rfl).1, (t.resident t.posU E rfl).1,
    mul_le_mul_of_nonneg_left (t.pairB (.inr rfl) hs) p.ho.le,
    mul_lt_mul_of_pos_left more p.hj, mul_pos p.hk (t.resident t.posL D rfl).1]

/-- The E surplus at S pays for subtracting its mass, even if R is unoccupied. -/
theorem adjustedE (t : Table p w x) {q : ℝ} (left : 0 < w R → q ≤ x R D)
    (right : 0 < w S → q ≤ x S D) :
    (w R + w S) * (p.k * q) < adjusted w * (-rate p (x L) E) := by
  have lowerR (hr : 0 < w R) : p.k * q < rate p (x R) E :=
    (mul_le_mul_of_nonneg_left (left hr) p.hk.le).trans_lt (t.lowR hr)
  have lowerS (hs : 0 < w S) : p.k * q + (-rate p (x L) E) < rate p (x S) E := by
    linarith only [t.lowS hs, mul_le_mul_of_nonneg_left (right hs) p.hk.le]
  have gain := t.pair_strict t.posP lowerR lowerS
  unfold adjusted
  linarith only [gain, t.massE]

theorem adjusted_pos (t : Table p w x) : 0 < adjusted w := by
  have h := t.adjustedE (q := 0) (fun hr => t.nonnegative hr D) (fun hs => t.nonnegative hs D)
  rw [mul_zero, mul_zero] at h
  by_contra! bad
  exact h.not_ge (mul_nonpos_of_nonpos_of_nonneg bad (neg_nonneg.mpr (t.weak t.posL E rfl)))

theorem boundA (t : Table p w x) :
    (w L + w R) * x U E <
      w V * (x V E - x U E) + w H * (x H E - x U E) := by
  have low (s : Row) (za : x s A = 0) (ze : x s E = 0) :
      p.b * x U E < rate p (x s) A := by
    rw [rate, za, ze]
    linarith only [t.eqAU, (t.resident t.posU A rfl).1]
  have high (s : Row) (za : x s A = 0) :
      -rate p (x s) A ≤ p.b * (x s E - x U E) := by
    rw [rate, za]
    linarith only [t.eqAU, (t.resident t.posU A rfl).1]
  have l := mul_lt_mul_of_pos_left
    (low L (t.absent t.posL A (by decide)) (t.absent t.posL E (by decide))) t.posL
  have r : w R * (p.b * x U E) ≤ w R * rate p (x R) A :=
    t.weighted R fun hs => (low R (t.absent hs A (by decide)) (t.absent hs E (by decide))).le
  have v : w V * (-rate p (x V) A) ≤ w V * (p.b * (x V E - x U E)) :=
    t.weighted V fun hs => high V (t.absent hs A (by decide))
  have z := mul_le_mul_of_nonneg_left (high H (t.absent t.posH A (by decide))) t.posH.le
  apply lt_of_mul_lt_mul_left _ p.hb.le
  linarith only [l, r, v, z, t.massA, t.keep J A rfl]

/-- The C comparison works at E_U and again at E_V. No sign of C at S is assumed. -/
theorem boundC (t : Table p w x) {q : ℝ} (hq : x U E ≤ q) :
    w H * (x H E - q) < (w R + w S) * x U E := by
  have high (s : Row) (hs : 0 < w s) (zc : x s C = 0) :
      -rate p (x s) C < p.f * x U E := by
    rw [rate, zc]
    linarith only [t.eqCU, (t.resident t.posU C rfl).1,
      mul_nonneg p.he (t.nonnegative hs B), mul_nonneg p.hg.le (t.nonnegative hs F),
      mul_nonneg p.hf.le (t.nonnegative hs E)]
  have low : p.f * (x H E - q) < rate p (x H) C := by
    rw [rate, t.absent t.posH C (by decide)]
    linarith only [t.eqCU, (t.resident t.posU C rfl).1, mul_le_mul_of_nonneg_left hq p.hf.le,
      mul_nonneg p.he (t.nonnegative t.posH B), mul_nonneg p.hg.le (t.nonnegative t.posH F)]
  have r := t.pair_strict t.posP
    (fun hs => high R hs (t.absent hs C (by decide)))
    (fun hs => high S hs (t.absent hs C (by decide)))
  apply lt_of_mul_lt_mul_left _ p.hf.le
  linarith only [mul_lt_mul_of_pos_left low t.posH, r, t.massC]

theorem adjustedA (t : Table p w x) :
    adjusted w * x U E < w V * (x V E - x U E) := by
  unfold adjusted
  linarith only [t.boundA, t.boundC le_rfl]

theorem forcesV (t : Table p w x) : 0 < w V ∧ x U E < x V E := by
  have h := (mul_pos t.adjusted_pos (t.resident t.posU E rfl).1).trans t.adjustedA
  have hv : 0 < w V := by
    refine (t.nonneg V).lt_of_ne ?_
    intro z
    rw [← z, zero_mul] at h
    exact (lt_irrefl _ h)
  refine ⟨hv, sub_pos.mp ?_⟩
  apply lt_of_mul_lt_mul_left _ hv.le
  rwa [mul_zero]

end Table

open Lean Elab Command in
run_cmd do
  for decl in #[``Table.pairB, ``Table.eqEH, ``Table.rateEL, ``Table.lowR, ``Table.lowS, ``Table.adjustedE, ``Table.adjusted_pos, ``Table.boundA, ``Table.boundC, ``Table.adjustedA, ``Table.forcesV] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.AD
