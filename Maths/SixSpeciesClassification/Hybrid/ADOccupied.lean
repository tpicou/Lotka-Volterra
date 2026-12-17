import Maths.SixSpeciesClassification.Hybrid.ADLaw

/-! The D sign at J is unrestricted. Its F equation and the F loss at U
force its D rate to be positive as soon as V and J are both occupied. -/
namespace Maths.SixSpeciesClassification.Hybrid.AD
open Joint60Support (Species)
open Joint60Support.Species Row

set_option maxHeartbeats 4000000
noncomputable section
variable {p : Parameters} {w : Row → ℝ} {x : Row → Species → ℝ}
namespace Table

theorem eqDV_of (t : Table p w x) (hv : 0 < w V) :
    p.r D - p.h * x V C - x V D - p.i * x V E = 0 := by
  simpa [rate, t.absent hv A (by decide)] using (t.resident hv D rfl).2

theorem gapEV (t : Table p w x) (hv : 0 < w V) : x U E < x V E := by
  have av := t.weak hv A rfl
  rw [rate, t.absent hv A (by decide)] at av
  apply lt_of_mul_lt_mul_left _ p.hb.le
  linarith only [av, t.eqAU, (t.resident t.posU A rfl).1]

theorem gapCV (t : Table p w x) (hv : 0 < w V) : x U C < x V C := by
  have cv := (t.resident hv C rfl).2
  simp [rate, t.absent hv B (by decide), t.absent hv F (by decide)] at cv
  linarith only [t.eqCU, cv, mul_lt_mul_of_pos_left (t.gapEV hv) p.hf]

theorem gainDJ (t : Table p w x) (hv : 0 < w V) (hj : 0 < w J) :
    0 < rate p (x J) D := by
  have ej : x J E < x V E := by
    have av := t.weak hv A rfl
    have aj := t.gain hj A rfl
    rw [rate, t.absent hv A (by decide)] at av
    rw [rate, t.absent hj A (by decide)] at aj
    apply lt_of_mul_lt_mul_left _ p.hb.le
    linarith only [av, aj]
  have cj : x J C < x U C := by
    have fu := t.weak t.posU F rfl
    have fj := (t.resident hj F rfl).2
    rw [rate, t.absent t.posU B (by decide), t.absent t.posU D (by decide),
      t.absent t.posU F (by decide)] at fu
    rw [rate, t.absent hj D (by decide)] at fj
    apply lt_of_mul_lt_mul_left _ p.hm.le
    linarith only [fu, fj, (t.resident hj F rfl).1, mul_pos p.hl (t.resident hj B rfl).1]
  rw [rate, t.absent hj A (by decide), t.absent hj D (by decide)]
  linarith only [t.eqDV_of hv, (t.resident hv D rfl).1,
    mul_lt_mul_of_pos_left (cj.trans (t.gapCV hv)) p.hh, mul_lt_mul_of_pos_left ej p.hi]

theorem keepDJ (t : Table p w x) (hv : 0 < w V) : 0 ≤ w J * rate p (x J) D := by
  rcases (t.nonneg J).eq_or_lt with z | hj
  · rw [← z, zero_mul]
  · exact (mul_pos hj (t.gainDJ hv hj)).le

/-- Without H the D mean requires J and the A mean then requires V.
The comparison at J contradicts the D mean. -/
theorem posH (t : Table p w x) : 0 < w H := by
  refine (t.nonneg H).lt_of_ne ?_
  intro zh
  have d := t.massD
  rw [← zh, zero_mul, zero_add] at d
  have u := mul_pos t.posU (t.gain t.posU D rfl)
  have hj : 0 < w J := by
    refine (t.nonneg J).lt_of_ne ?_
    intro zj
    rw [← zj, zero_mul] at d
    exact u.not_ge d
  have hv : 0 < w V := by
    refine (t.nonneg V).lt_of_ne ?_
    intro zv
    have a := t.massA
    rw [← zh, ← zv, zero_mul, zero_mul] at a
    linarith only [a, t.keep L A rfl, t.keep R A rfl, mul_pos hj (t.gain hj A rfl)]
  linarith only [d, u, t.keepDJ hv]

theorem posP (t : Table p w x) : 0 < w R + w S := by
  by_contra! q
  have zr : w R = 0 := by linarith only [q, t.nonneg R, t.nonneg S]
  have zs : w S = 0 := by linarith only [q, t.nonneg R, t.nonneg S]
  have c := t.massC
  rw [zr, zs, zero_mul, zero_mul, zero_add] at c
  exact (mul_pos t.posH (t.gain t.posH C rfl)).not_ge c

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
  for decl in #[``Table.eqDV_of, ``Table.gapEV, ``Table.gapCV, ``Table.gainDJ, ``Table.keepDJ, ``Table.posH, ``Table.posP, ``Table.posL] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.AD
