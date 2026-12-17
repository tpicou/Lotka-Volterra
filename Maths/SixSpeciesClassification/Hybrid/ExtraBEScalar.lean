import Maths.SixSpeciesClassification.Hybrid.ExtraBEAdjusted

/-! The five comparisons close on a single ten-row occupation law.
The statement only assumes the displayed normalized equations, signs at
occupied rows, nonnegative masses, and nonpositive mean growth. -/
namespace Maths.SixSpeciesClassification.Hybrid.ExtraBE
open Joint60Support (Species)
open Joint60Support.Species Row

set_option maxHeartbeats 4000000
noncomputable section
variable {p : Parameters} {w : Row → ℝ} {x : Row → Species → ℝ}
namespace Table

theorem gapC (t : Table p w x) : x U C < x V C := by
  have hv := t.forcesV.1
  have cv := (t.resident hv C rfl).2
  simp [rate, t.absent hv B (by decide), t.absent hv F (by decide)] at cv
  linarith only [t.eqCU, cv, mul_lt_mul_of_pos_left t.forcesV.2 p.hf]

theorem eqDV (t : Table p w x) :
    p.r D - p.h * x V C - x V D - p.i * x V E = 0 :=
  (t.resident t.forcesV.1 D rfl).2

theorem eqEV (t : Table p w x) : p.r E + p.k * x V D - x V E = 0 := by
  have hv := t.forcesV.1
  simpa [rate, t.absent hv A (by decide), t.absent hv B (by decide), t.absent hv F (by decide)]
    using (t.resident hv E rfl).2

/-- The E bound uses the very same mass as adjustedA. With W0 absent
we can now use the equations at V instead of comparing B populations. -/
theorem boundE (t : Table p w x) :
    (w R + w S) * (p.h * x V C) < adjusted w * (x V D - x L D) := by
  have hv := t.forcesV.1
  have hEV := (t.resident hv E rfl).1
  have hDV := (t.resident hv D rfl).1
  have low : (w R + w S) * (p.k * (p.h * x V C)) <
      adjusted w * (-rate p (x L) E) := by
    unfold adjusted
    split
    · rename_i h0
      have h : p.h * x V C < p.r D := by
        linarith only [t.eqDV, hDV, mul_pos p.hi hEV]
      exact (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h p.hk) t.posP).trans (t.adjustedE h0)
    · have delta : p.h * x V C < p.r D - x V D := by
        linarith only [t.eqDV, mul_pos p.hi hEV]
      have small : p.k * (p.h * x V C) < p.r E + p.k * p.r D := by
        linarith only [t.eqEV, hEV, mul_lt_mul_of_pos_left delta p.hk]
      have lower (s : Row) (mem : s = R ∨ s = S) (hs : 0 < w s) :
          p.k * (p.h * x V C) < rate p (x s) E := by
        have ze := t.absent hs E (by rcases mem with rfl | rfl <;> decide)
        rw [rate, ze, t.pairD mem hs]
        linarith only [small, mul_nonneg p.hj (t.nonnegative hs A),
          mul_nonneg p.ho (t.nonnegative hs B), mul_nonneg p.hu (t.nonnegative hs F)]
      have q := t.pair_strict t.posP (lower R (.inl rfl)) (lower S (.inr rfl))
      linarith only [q, t.massE]
  have high : -rate p (x L) E < p.k * (x V D - x L D) := by
    rw [t.rateEL]
    linarith only [t.eqEV, hEV, mul_nonneg p.hu (t.nonnegative t.posL F)]
  apply lt_of_mul_lt_mul_left _ p.hk.le
  linarith only [low, mul_lt_mul_of_pos_left high t.adjusted_pos]

theorem gapD (t : Table p w x) : x L D < x V D := by
  have pos := mul_pos t.posP (mul_pos p.hh (t.resident t.forcesV.1 C rfl).1)
  apply sub_pos.mp
  apply lt_of_mul_lt_mul_left _ t.adjusted_pos.le
  rw [mul_zero]
  exact pos.trans t.boundE

theorem boundD (t : Table p w x) :
    w U * x V D <
      p.i * (w W * (x W E - x V E) + w W0 * (x W0 E - x V E)) := by
  have low : x V D < rate p (x U) D := by
    rw [rate, t.absent t.posU D (by decide)]
    linarith only [t.eqDV, mul_lt_mul_of_pos_left t.gapC p.hh,
      mul_lt_mul_of_pos_left t.forcesV.2 p.hi]
  have high (s : Row) (mem : s = W ∨ s = W0) (hs : 0 < w s) :
      -rate p (x s) D < p.i * (x s E - x V E) := by
    have zc := t.absent hs C (by rcases mem with rfl | rfl <;> decide)
    have zd := t.absent hs D (by rcases mem with rfl | rfl <;> decide)
    rw [rate, zc, zd]
    linarith only [t.eqDV, (t.resident t.forcesV.1 D rfl).1,
      mul_pos p.hh (t.resident t.forcesV.1 C rfl).1]
  have upper := t.pair_strict t.posH (high W (.inl rfl)) (high W0 (.inr rfl))
  linarith only [upper, mul_lt_mul_of_pos_left low t.posU, t.massD]

theorem posF (t : Table p w x) : 0 < p.r F := by
  have lift (s : Row) (mem : s = W ∨ s = W0) (hs : 0 < w s) : 0 < p.r F := by
    have hf := t.resident hs F (by rcases mem with rfl | rfl <;> rfl)
    have zc := t.absent hs C (by rcases mem with rfl | rfl <;> decide)
    have zd := t.absent hs D (by rcases mem with rfl | rfl <;> decide)
    have eq := hf.2
    rw [rate, zc, zd] at eq
    linarith only [eq, hf.1, mul_nonneg p.hl (t.nonnegative hs B)]
  by_cases hw : 0 < w W
  · exact lift W (.inl rfl) hw
  · exact lift W0 (.inr rfl) (by linarith only [t.posH, le_of_not_gt hw])

theorem boundF (t : Table p w x) : w V * (p.i * x V E) < w U * (p.h * x U C) := by
  have hv := t.forcesV.1
  have dl := (t.resident t.posL D rfl).2
  rw [rate, t.absent t.posL E (by decide)] at dl
  have gap : p.i * x V E < p.h * (x L C - x V C) := by
    linarith only [t.eqDV, dl, t.gapD]
  have low : p.m * (x L C - x V C) < rate p (x V) F := by
    have fl := (t.resident t.posL F rfl).2
    rw [rate, t.absent t.posL B (by decide)] at fl
    rw [rate, t.absent hv B (by decide), t.absent hv F (by decide)]
    linarith only [fl, (t.resident t.posL F rfl).1,
      mul_le_mul_of_nonneg_left t.gapD.le p.hn]
  have high : -rate p (x U) F < p.m * x U C := by
    rw [rate, t.absent t.posU B (by decide), t.absent t.posU D (by decide),
      t.absent t.posU F (by decide)]
    linarith only [t.posF]
  have mass : w V * (x L C - x V C) < w U * x U C := by
    apply lt_of_mul_lt_mul_left _ p.hm.le
    linarith only [mul_lt_mul_of_pos_left low hv, t.massF, mul_lt_mul_of_pos_left high t.posU]
  linarith only [mul_lt_mul_of_pos_left gap hv, mul_lt_mul_of_pos_left mass p.hh]

end Table

/-- No nonempty occupation law on these ten rows can give nonpositive
mean growth to all six species. -/
theorem excludes (t : Table p w x) : False := by
  have hu := t.posU
  have hv := t.forcesV.1
  have eu := (t.resident hu E rfl).1
  have cu := (t.resident hu C rfl).1
  have dv := (t.resident hv D rfl).1
  have a : adjusted w * x U E < w V * x V E :=
    t.adjustedA.trans (mul_lt_mul_of_pos_left (sub_lt_self (x V E) eu) hv)
  have c := t.boundC t.forcesV.2.le
  have e : (w R + w S) * (p.h * x U C) < adjusted w * x V D :=
    ((mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left t.gapC p.hh) t.posP).trans t.boundE).trans_le
      (mul_le_mul_of_nonneg_left (sub_le_self _ (t.nonnegative t.posL D)) t.adjusted_pos.le)
  linarith only [mul_lt_mul_of_pos_right a (mul_pos p.hi dv),
    mul_lt_mul_of_pos_right c (mul_pos p.hi (mul_pos p.hh cu)),
    mul_lt_mul_of_pos_right t.boundD (mul_pos p.hh cu),
    mul_lt_mul_of_pos_right e (mul_pos p.hi eu),
    mul_lt_mul_of_pos_right t.boundF dv]

open Lean Elab Command in
run_cmd do
  for decl in #[``Table.gapC, ``Table.boundE, ``Table.gapD, ``Table.boundD, ``Table.posF, ``Table.boundF, ``excludes] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.ExtraBE
