import Maths.SixSpeciesClassification.Hybrid.ExtraBECore

/-! Isolated records. The two main rows Y and Z give a strict F comparison
even when E receives an additional nonnegative F gain. A third row then
excludes the law. No X row is needed in the W branch. -/
namespace Maths.SixSpeciesClassification.Hybrid.ExtraBE.Isolated
open Joint60Support (Species)
open Joint60Support.Species

set_option maxHeartbeats 4000000
noncomputable section

/-- Y can have either a resident or a weak D and E. No population
comparison between Y and Z is assumed. -/
structure Pair (p : Parameters) (y z : Species → ℝ) : Prop where
  ya : y A = 0
  yb : Fits (y B) (rate p y B) .resident
  yc : Fits (y C) (rate p y C) .weak
  yd : rate p y D ≤ 0
  ye : rate p y E ≤ 0
  za : Fits (z A) (rate p z A) .weak
  zb : z B = 0
  zc : Fits (z C) (rate p z C) .resident
  zd : Fits (z D) (rate p z D) .resident
  ze : Fits (z E) (rate p z E) .resident

variable {p : Parameters} {y z : Species → ℝ}

theorem Pair.gapD (q : Pair p y z) (gap : y E < z E) : z D < y D := by
  have yd := q.yd
  have zd := q.zd.2
  rw [rate, q.yc.1] at yd
  rw [rate] at zd
  linarith only [yd, zd, mul_pos p.hh q.zc.1, mul_lt_mul_of_pos_left gap p.hi]

theorem Pair.scaledF (q : Pair p y z) (gap : y E < z E) : p.u * y F < p.u * z F := by
  have ye := q.ye
  have ze := q.ze.2
  rw [rate, q.ya] at ye
  rw [rate, q.za.1, q.zb] at ze
  linarith only [ye, ze, gap, mul_lt_mul_of_pos_left (q.gapD gap) p.hk,
    mul_nonneg p.ho q.yb.1.le]

theorem Pair.gapF (q : Pair p y z) : y F < z F := by
  by_contra! bad
  have gap : y E < z E := by
    have yc := q.yc.2
    have zc := q.zc.2
    rw [rate, q.yc.1] at yc
    rw [rate, q.zb] at zc
    apply lt_of_mul_lt_mul_left _ p.hf.le
    linarith only [yc, zc, q.zc.1, mul_nonneg p.he q.yb.1.le,
      mul_le_mul_of_nonneg_left bad p.hg]
  exact (q.scaledF gap).not_ge (mul_le_mul_of_nonneg_left bad p.hu)

/-- Common final step, using only F comparisons. In the ACE case
the comparisons come directly from zero F mass at X. -/
theorem Pair.comparisons (q : Pair p y z) (x : Species → ℝ)
    (xa : Fits (x A) (rate p x A) .resident)
    (xb : x B = 0) (xc : Fits (x C) (rate p x C) .resident)
    (xd : x D = 0) (fy : x F ≤ y F) (fz : x F ≤ z F)
    (stop : p.u = 0 ∨ y D = 0) : False := by
  have ey : y E < x E := by
    have a := xc.2
    have b := q.yc.2
    rw [rate, xb] at a
    rw [rate, q.yc.1] at b
    apply lt_of_mul_lt_mul_left _ p.hf.le
    linarith only [a, b, xc.1, mul_nonneg p.he q.yb.1.le,
      mul_le_mul_of_nonneg_left fy p.hg]
  have ez : x E < z E := by
    have a := xa.2
    have b := q.za.2
    rw [rate, xd] at a
    rw [rate, q.za.1] at b
    apply lt_of_mul_lt_mul_left _ p.hb.le
    linarith only [a, b, xa.1, mul_nonneg p.ha q.zd.1.le,
      mul_le_mul_of_nonneg_left fz p.hc]
  rcases stop with hu | hd
  · have h := q.scaledF (ey.trans ez)
    rw [hu, zero_mul, zero_mul] at h
    exact lt_irrefl _ h
  · linarith only [hd, q.zd.1, q.gapD (ey.trans ez)]

/-- No B sign at X or Z is needed when X = ACE. -/
theorem Pair.withACE (q : Pair p y z) (x : Species → ℝ)
    (xa : Fits (x A) (rate p x A) .resident)
    (xb : x B = 0) (xc : Fits (x C) (rate p x C) .resident)
    (xd : x D = 0) (xf : x F = 0) (fy : 0 ≤ y F) (fz : 0 ≤ z F)
    (stop : p.u = 0 ∨ y D = 0) : False :=
  q.comparisons x xa xb xc xd (by rw [xf]; exact fy) (by rw [xf]; exact fz) stop

/-- Take Y = BDEF when u vanishes, or Y = BEF with arbitrary u.
In either case X can be ACE or ACEF. -/
theorem Pair.withX (q : Pair p y z) (x : Species → ℝ)
    (xa : Fits (x A) (rate p x A) .resident)
    (xb : Fits (x B) (rate p x B) .weak)
    (xc : Fits (x C) (rate p x C) .resident)
    (xd : x D = 0) (zb : 0 < rate p z B)
    (stop : p.u = 0 ∨ y D = 0) : False := by
  have yb := q.yb.2
  have xweak := xb.2
  rw [rate, xb.1] at xweak
  rw [rate] at yb
  rw [rate, q.zb] at zb
  have fy : x F ≤ y F := by
    by_contra! bad
    linarith only [xweak, yb, q.yb.1, mul_le_mul_of_nonneg_left bad.le p.hd]
  have fz : x F ≤ z F := by
    by_contra! bad
    linarith only [xweak, zb, mul_le_mul_of_nonneg_left bad.le p.hd]
  exact q.comparisons x xa xb.1 xc xd fy fz stop

/-- W is ABEF, AEF or ADEF. The B comparison uses the weak branch
directly. If B is resident then D is absent at W. -/
theorem Pair.withW (q : Pair p y z) (w : Species → ℝ)
    (yd : 0 ≤ y D)
    (yf : Fits (y F) (rate p y F) .resident)
    (zf : Fits (z F) (rate p z F) .resident)
    (wa : Fits (w A) (rate p w A) .resident)
    (wb : Fits (w B) (rate p w B) .weak ∨
      (Fits (w B) (rate p w B) .resident ∧ w D = 0))
    (wc : w C = 0) (wd : rate p w D ≤ 0)
    (wf : Fits (w F) (rate p w F) .resident) : False := by
  have fy := yf.2
  have fw := wf.2
  have byeq := q.yb.2
  rw [rate, q.yc.1] at fy
  rw [rate, wc] at fw
  rw [rate] at byeq
  have both : w F < z F ∧ w D < z D := by
    rcases wb with weak | ⟨resident, absent⟩
    · have bw := weak.2
      rw [rate, weak.1] at bw
      have wy : w F ≤ y F := by
        by_contra! bad
        linarith only [bw, byeq, q.yb.1, mul_le_mul_of_nonneg_left bad.le p.hd]
      have wz := wy.trans_lt q.gapF
      have fz := zf.2
      rw [rate, q.zb] at fz
      rw [weak.1] at fw
      refine ⟨wz, ?_⟩
      by_contra! bad
      linarith only [fz, fw, wz, mul_pos p.hm q.zc.1, mul_le_mul_of_nonneg_left bad p.hn]
    · have bw := resident.2
      rw [rate] at bw
      rw [absent] at fw
      have wy : w F ≤ y F := by
        by_contra! bad
        have leB : y B ≤ w B := by
          linarith only [bw, byeq, mul_le_mul_of_nonneg_left bad.le p.hd]
        linarith only [fy, fw, bad, mul_nonneg p.hn yd, mul_le_mul_of_nonneg_left leB p.hl]
      exact ⟨wy.trans_lt q.gapF, by rw [absent]; exact q.zd.1⟩
  have gap : z E < w E := by
    have dz := q.zd.2
    rw [rate] at dz
    rw [rate, wc] at wd
    apply lt_of_mul_lt_mul_left _ p.hi.le
    linarith only [dz, wd, both.2, mul_pos p.hh q.zc.1]
  have az := q.za.2
  have aw := wa.2
  rw [rate, q.za.1] at az
  rw [rate] at aw
  linarith only [az, aw, wa.1, mul_lt_mul_of_pos_left gap p.hb,
    mul_le_mul_of_nonneg_left both.1.le p.hc, mul_le_mul_of_nonneg_left both.2.le p.ha]

open Lean Elab Command in
run_cmd do
  for decl in #[``Pair.gapD, ``Pair.scaledF, ``Pair.gapF, ``Pair.comparisons, ``Pair.withACE, ``Pair.withX, ``Pair.withW] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.ExtraBE.Isolated
