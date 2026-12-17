-- The final inequalities do not require a loss of A at H.
import Maths.SixSpeciesClassification.Hybrid.ADAdjusted

/-! Five weighted inequalities for the seven-support law. All uses of the
resident equations at V come after the proof of its positive weight. -/
namespace Maths.SixSpeciesClassification.Hybrid.AD
open Joint60Support (Species)
open Joint60Support.Species Row

set_option maxHeartbeats 4000000
noncomputable section
variable {p : Parameters} {w : Row → ℝ} {x : Row → Species → ℝ}
namespace Table

theorem gapC (t : Table p w x) : x U C < x V C :=
  t.gapCV t.forcesV.1

theorem eqDV (t : Table p w x) :
    p.r D - p.h * x V C - x V D - p.i * x V E = 0 :=
  t.eqDV_of t.forcesV.1

theorem eqEV (t : Table p w x) : p.r E + p.k * x V D - x V E = 0 := by
  have hv := t.forcesV.1
  simpa [rate, t.absent hv A (by decide), t.absent hv B (by decide)]
    using (t.resident hv E rfl).2

theorem pairD (t : Table p w x) {s : Row} (mem : s = R ∨ s = S) (hs : 0 < w s) :
    p.h * x V C < x s D := by
  have d := (t.resident hs D (by rcases mem with rfl | rfl <;> rfl)).2
  have zc := t.absent hs C (by rcases mem with rfl | rfl <;> decide)
  have ze := t.absent hs E (by rcases mem with rfl | rfl <;> decide)
  rw [rate, zc, ze] at d
  linarith only [t.eqDV, d, mul_nonneg p.hp.le (t.nonnegative hs A),
    (t.resident t.forcesV.1 D rfl).1, mul_pos p.hi (t.resident t.forcesV.1 E rfl).1]

theorem boundE (t : Table p w x) :
    (w R + w S) * (p.h * x V C) < adjusted w * (x V D - x L D) := by
  have low := t.adjustedE (q := p.h * x V C)
    (fun hr => (t.pairD (.inl rfl) hr).le)
    (fun hs => (t.pairD (.inr rfl) hs).le)
  have high : -rate p (x L) E < p.k * (x V D - x L D) := by
    rw [t.rateEL]
    linarith only [t.eqEV, (t.resident t.forcesV.1 E rfl).1]
  apply lt_of_mul_lt_mul_left _ p.hk.le
  linarith only [low, mul_lt_mul_of_pos_left high t.adjusted_pos]

theorem gapD (t : Table p w x) : x L D < x V D := by
  have pos := mul_pos t.posP (mul_pos p.hh (t.resident t.forcesV.1 C rfl).1)
  apply sub_pos.mp
  apply lt_of_mul_lt_mul_left _ t.adjusted_pos.le
  rw [mul_zero]
  exact pos.trans t.boundE

theorem boundD (t : Table p w x) :
    w U * x V D < p.i * (w H * (x H E - x V E)) := by
  have low : x V D < rate p (x U) D := by
    rw [rate, t.absent t.posU D (by decide)]
    linarith only [t.eqDV, mul_lt_mul_of_pos_left t.gapC p.hh,
      mul_lt_mul_of_pos_left t.forcesV.2 p.hi, mul_pos p.hp (t.resident t.posU A rfl).1]
  have high : -rate p (x H) D < p.i * (x H E - x V E) := by
    rw [rate, t.absent t.posH A (by decide), t.absent t.posH C (by decide),
      t.absent t.posH D (by decide)]
    linarith only [t.eqDV, (t.resident t.forcesV.1 D rfl).1,
      mul_pos p.hh (t.resident t.forcesV.1 C rfl).1]
  linarith only [mul_lt_mul_of_pos_left low t.posU, mul_lt_mul_of_pos_left high t.posH,
    t.keepDJ t.forcesV.1, t.massD]

theorem posF (t : Table p w x) : 0 < p.r F := by
  have eq := (t.resident t.posH F rfl).2
  rw [rate, t.absent t.posH C (by decide), t.absent t.posH D (by decide)] at eq
  linarith only [eq, (t.resident t.posH F rfl).1, mul_pos p.hl (t.resident t.posH B rfl).1]

theorem boundF (t : Table p w x) : w V * (p.i * x V E) < w U * (p.h * x U C) := by
  have hv := t.forcesV.1
  have dl := (t.resident t.posL D rfl).2
  rw [rate, t.absent t.posL A (by decide), t.absent t.posL E (by decide)] at dl
  have gap : p.i * x V E < p.h * (x L C - x V C) := by
    linarith only [t.eqDV, dl, t.gapD]
  have low : p.m * (x L C - x V C) < rate p (x V) F := by
    have fl := (t.resident t.posL F rfl).2
    rw [rate, t.absent t.posL B (by decide)] at fl
    rw [rate, t.absent hv B (by decide), t.absent hv F (by decide)]
    linarith only [fl, (t.resident t.posL F rfl).1,
      mul_le_mul_of_nonneg_left t.gapD.le p.hn.le]
  have high : -rate p (x U) F < p.m * x U C := by
    rw [rate, t.absent t.posU B (by decide), t.absent t.posU D (by decide),
      t.absent t.posU F (by decide)]
    linarith only [t.posF]
  have mass : w V * (x L C - x V C) < w U * x U C := by
    apply lt_of_mul_lt_mul_left _ p.hm.le
    linarith only [mul_lt_mul_of_pos_left low hv, t.massF, mul_lt_mul_of_pos_left high t.posU]
  linarith only [mul_lt_mul_of_pos_left gap hv, mul_lt_mul_of_pos_left mass p.hh]

/-- No nonempty occupation law on these seven rows has nonpositive growth
means for all six species. The two unrestricted absent rates are retained. -/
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

end Table

open Lean Elab Command in
run_cmd do
  for decl in #[``Table.gapC, ``Table.eqDV, ``Table.eqEV, ``Table.pairD, ``Table.boundE, ``Table.gapD, ``Table.boundD, ``Table.posF, ``Table.boundF, ``Table.excludes] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.AD
