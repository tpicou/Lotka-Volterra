import Maths.SixSpeciesClassification.Hybrid.ExtraBECore

/-! Use the same adjusted mass in the A and E inequalities. V is
forced before invoking any resident equation at V. -/
namespace Maths.SixSpeciesClassification.Hybrid.ExtraBE
open Joint60Support (Species)
open Joint60Support.Species Row

set_option maxHeartbeats 4000000
noncomputable section
variable {p : Parameters} {w : Row → ℝ} {x : Row → Species → ℝ}
namespace Table

theorem pairD (t : Table p w x) {s : Row} (mem : s = R ∨ s = S) (hs : 0 < w s) :
    x s D = p.r D := by
  have d := (t.resident hs D (by rcases mem with rfl | rfl <;> rfl)).2
  have zc := t.absent hs C (by rcases mem with rfl | rfl <;> decide)
  have ze := t.absent hs E (by rcases mem with rfl | rfl <;> decide)
  simp [rate, zc, ze] at d
  exact (sub_eq_zero.mp d).symm

/-- Comparison of the resident B,F pair with the W0 row. It is used
separately at R and at S, with no requirement that both be occupied. -/
theorem pairB (t : Table p w x) (h0 : 0 < w W0) {s : Row}
    (mem : s = R ∨ s = S) (hs : 0 < w s) : x W0 B ≤ x s B := by
  have b := (t.resident hs B (by rcases mem with rfl | rfl <;> rfl)).2
  have f := (t.resident hs F (by rcases mem with rfl | rfl <;> rfl)).2
  have d := (t.resident hs D (by rcases mem with rfl | rfl <;> rfl)).1
  have b0 := (t.resident h0 B rfl).2
  have f0 := (t.resident h0 F rfl).2
  have zc := t.absent hs C (by rcases mem with rfl | rfl <;> decide)
  simp [rate, zc] at b f
  simp [rate, t.absent h0 C (by decide), t.absent h0 D (by decide)] at b0 f0
  by_contra! bad
  have more : x W0 F ≤ x s F := by
    linarith only [f, f0, mul_nonneg p.hn d.le, mul_le_mul_of_nonneg_left bad.le p.hl]
  linarith only [b, b0, bad, mul_le_mul_of_nonneg_left more p.hd]

theorem pairF (t : Table p w x) (h0 : 0 < w W0) {s : Row}
    (mem : s = R ∨ s = S) (hs : 0 < w s) : x W0 F ≤ x s F := by
  have b := (t.resident hs B (by rcases mem with rfl | rfl <;> rfl)).2
  have f := (t.resident hs F (by rcases mem with rfl | rfl <;> rfl)).2
  have d := (t.resident hs D (by rcases mem with rfl | rfl <;> rfl)).1
  have b0 := (t.resident h0 B rfl).2
  have f0 := (t.resident h0 F rfl).2
  have zc := t.absent hs C (by rcases mem with rfl | rfl <;> decide)
  simp [rate, zc] at b f
  simp [rate, t.absent h0 C (by decide), t.absent h0 D (by decide)] at b0 f0
  by_contra! bad
  have leB : x s B ≤ x W0 B := by
    linarith only [b, b0, mul_le_mul_of_nonneg_left bad.le p.hd]
  linarith only [f, f0, bad, mul_nonneg p.hn d.le, mul_le_mul_of_nonneg_left leB p.hl]

theorem eqE0 (t : Table p w x) (h0 : 0 < w W0) :
    p.r E + p.o * x W0 B + p.u * x W0 F - x W0 E = 0 := by
  simpa [rate, t.absent h0 A (by decide), t.absent h0 D (by decide)]
    using (t.resident h0 E rfl).2

theorem rateEL (t : Table p w x) :
    rate p (x L) E = p.r E + p.k * x L D + p.u * x L F := by
  simp [rate, t.absent t.posL A (by decide), t.absent t.posL B (by decide),
    t.absent t.posL E (by decide)]

theorem lowR (t : Table p w x) (h0 : 0 < w W0) (hr : 0 < w R) :
    p.k * p.r D < rate p (x R) E := by
  rw [rate, t.absent hr E (by decide), t.pairD (.inl rfl) hr]
  linarith only [t.eqE0 h0, (t.resident h0 E rfl).1,
    mul_le_mul_of_nonneg_left (t.pairB h0 (.inl rfl) hr) p.ho,
    mul_le_mul_of_nonneg_left (t.pairF h0 (.inl rfl) hr) p.hu,
    mul_nonneg p.hj (t.nonnegative hr A)]

theorem lowS (t : Table p w x) (h0 : 0 < w W0) (hs : 0 < w S) :
    p.k * p.r D + (-rate p (x L) E) < rate p (x S) E := by
  have a := (t.resident hs A rfl).2
  simp [rate, t.absent hs E (by decide)] at a
  have more : x U A < x S A := by
    linarith only [a, t.eqAU, mul_pos p.hb (t.resident t.posU E rfl).1,
      mul_nonneg p.ha (t.nonnegative hs D), mul_nonneg p.hc (t.nonnegative hs F)]
  have eu := (t.resident t.posU E rfl).2
  simp [rate, t.absent t.posU D (by decide), t.absent t.posU B (by decide),
    t.absent t.posU F (by decide)] at eu
  rw [t.rateEL, rate, t.absent hs E (by decide), t.pairD (.inr rfl) hs]
  linarith only [t.eqE0 h0, eu, (t.resident h0 E rfl).1, (t.resident t.posU E rfl).1,
    mul_le_mul_of_nonneg_left (t.pairB h0 (.inr rfl) hs) p.ho, mul_le_mul_of_nonneg_left more.le p.hj,
    mul_le_mul_of_nonneg_left (t.pairF h0 (.inr rfl) hs) p.hu,
    mul_nonneg p.hu (t.nonnegative t.posL F),
    mul_pos p.hk (t.resident t.posL D rfl).1]

/-- The E gain retained at S pays for the subtraction of w S. -/
theorem adjustedE (t : Table p w x) (h0 : 0 < w W0) :
    (w R + w S) * (p.k * p.r D) < (w L - w S) * (-rate p (x L) E) := by
  have gain := t.pair_strict t.posP (t.lowR h0) (t.lowS h0)
  linarith only [gain, t.massE]

theorem adjusted_pos (t : Table p w x) : 0 < adjusted w := by
  unfold adjusted
  split
  · rename_i h0
    have h := (mul_pos t.posP (mul_pos p.hk t.posD)).trans (t.adjustedE h0)
    by_contra! bad
    exact h.not_ge (mul_nonpos_of_nonpos_of_nonneg bad (neg_nonneg.mpr (t.weak t.posL E rfl)))
  · exact t.posL

theorem boundA (t : Table p w x) :
    (w L + w R) * x U E <
      w V * (x V E - x U E) + w W0 * (x W0 E - x U E) := by
  have low (s : Row) (hs : 0 < w s) (za : x s A = 0) (ze : x s E = 0) :
      p.b * x U E < rate p (x s) A := by
    rw [rate, za, ze]
    linarith only [t.eqAU, (t.resident t.posU A rfl).1,
      mul_nonneg p.ha (t.nonnegative hs D), mul_nonneg p.hc (t.nonnegative hs F)]
  have high (s : Row) (hs : 0 < w s) (za : x s A = 0) :
      -rate p (x s) A ≤ p.b * (x s E - x U E) := by
    rw [rate, za]
    linarith only [t.eqAU, (t.resident t.posU A rfl).1,
      mul_nonneg p.ha (t.nonnegative hs D), mul_nonneg p.hc (t.nonnegative hs F)]
  have l := mul_lt_mul_of_pos_left
    (low L t.posL (t.absent t.posL A (by decide)) (t.absent t.posL E (by decide))) t.posL
  have r : w R * (p.b * x U E) ≤ w R * rate p (x R) A :=
    t.weighted R fun hs => (low R hs (t.absent hs A (by decide)) (t.absent hs E (by decide))).le
  have v : w V * (-rate p (x V) A) ≤ w V * (p.b * (x V E - x U E)) :=
    t.weighted V fun hs => high V hs (t.absent hs A (by decide))
  have z : w W0 * (-rate p (x W0) A) ≤ w W0 * (p.b * (x W0 E - x U E)) :=
    t.weighted W0 fun hs => high W0 hs (t.absent hs A (by decide))
  apply lt_of_mul_lt_mul_left _ p.hb.le
  linarith only [l, r, v, z, t.massA]

/-- The same C comparison applies first at E_U and then at E_V. -/
theorem boundC (t : Table p w x) {q : ℝ} (hq : x U E ≤ q) :
    w W * (x W E - q) + w W0 * (x W0 E - q) < (w R + w S) * x U E := by
  have high (s : Row) (hs : 0 < w s) (zc : x s C = 0) :
      -rate p (x s) C < p.f * x U E := by
    rw [rate, zc]
    linarith only [t.eqCU, (t.resident t.posU C rfl).1,
      mul_nonneg p.he (t.nonnegative hs B), mul_nonneg p.hg (t.nonnegative hs F),
      mul_nonneg p.hf.le (t.nonnegative hs E)]
  have h := t.pair_strict t.posH (fun hs => t.lowC (.inl rfl) hs hq)
    (fun hs => t.lowC (.inr rfl) hs hq)
  have r := t.pair_strict t.posP
    (fun hs => high R hs (t.absent hs C (by decide)))
    (fun hs => high S hs (t.absent hs C (by decide)))
  apply lt_of_mul_lt_mul_left _ p.hf.le
  linarith only [h, r, t.massC]

/-- Eliminate the W0 term without treating R and S interchangeably.
The right side vanishes if V has zero mass, regardless of x V E. -/
theorem adjustedA (t : Table p w x) :
    adjusted w * x U E < w V * (x V E - x U E) := by
  unfold adjusted
  split
  · have h : w W * 0 ≤ w W * (x W E - x U E) :=
      t.weighted W fun hs => (sub_pos.mpr (t.gapH (.inl rfl) hs)).le
    linarith only [t.boundA, t.boundC le_rfl, h]
  · rename_i bad
    have z := le_antisymm (le_of_not_gt bad) (t.nonneg W0)
    have h := t.boundA
    rw [z, zero_mul] at h
    linarith only [h, mul_nonneg (t.nonneg R) (t.nonnegative t.posU E)]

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
  for decl in #[``Table.pairB, ``Table.pairF, ``Table.lowR, ``Table.lowS, ``Table.adjustedE, ``Table.adjusted_pos, ``Table.boundA, ``Table.boundC, ``Table.adjustedA, ``Table.forcesV] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.ExtraBE
