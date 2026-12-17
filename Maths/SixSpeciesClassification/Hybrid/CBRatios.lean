import Maths.SixSpeciesClassification.Hybrid.ExtraBECore
import Maths.SixSpeciesClassification.Hybrid.Joint60Ratios

/-! A ratio exclusion with a free B column and two alternative B masks.
Only the displayed resident and absent coordinates enter the proof.
The additional E inputs can be dropped from the mass inequality once
the eight-role law has supplied the positive masses. -/
namespace Maths.SixSpeciesClassification.Hybrid.ExtraCB
open Joint60Support Joint60Support.Row Joint60Support.Species
open ExtraBE (Parameters rate)
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option Elab.async false

def residents : Row → List Species
  | U => [A,C,E]
  | V => [C,D,E]
  | L => [D,F]
  | W => [F]
  | R | S => [D]
  | M | N => []

def zeros : Row → List Species
  | U => [B,D,F]
  | V => [A,B,F]
  | L => [A,B,E]
  | W => [C,D]
  | R | S => [C,E]
  | M | N => []

structure RatioTable (p : Parameters) (w : Row → ℝ) (x : Row → Species → ℝ) : Prop where
  law : Law w (fun s => rate p (x s))
  nn : ∀ s, 0 < w s → ∀ i, 0 ≤ x s i
  resident : ∀ s, 0 < w s → ∀ i ∈ residents s, 0 < x s i ∧ rate p (x s) i = 0
  absent : ∀ s, 0 < w s → ∀ i ∈ zeros s, x s i = 0

def reducedE (p : Parameters) (z : Species → ℝ) : ℝ := p.r E + p.j * z A + p.k * z D

variable {p : Parameters} {w : Row → ℝ} {x : Row → Species → ℝ}

theorem RatioTable.reduced (t : RatioTable p w x) (s : Row) (hs : 0 < w s)
    (hz : E ∈ zeros s) : reducedE p (x s) ≤ rate p (x s) E := by
  rw [reducedE,rate,t.absent s hs E hz]
  linarith only [mul_nonneg p.ho (t.nn s hs B),mul_nonneg p.hu (t.nn s hs F)]

theorem RatioTable.mass (t : RatioTable p w x) :
    pairMass w * average w (fun s => reducedE p (x s)) ≤ w L * (-reducedE p (x L)) := by
  have b := t.law.bounds
  have smaller (s : Row) (z : E ∈ zeros s) :
      w s * reducedE p (x s) ≤ w s * rate p (x s) E := by
    rcases (t.law.nonneg s).eq_or_lt with h | h
    · rw [← h,zero_mul,zero_mul]
    · exact mul_le_mul_of_nonneg_left (t.reduced s h z) h.le
  have orig := b.massE
  rw [pair_mul b.posP] at orig ⊢
  exact (add_le_add (smaller R (by decide)) (smaller S (by decide))).trans
    (orig.trans (mul_le_mul_of_nonneg_left
      (neg_le_neg (t.reduced L b.posL (by decide))) b.posL.le))

theorem ratios (t : RatioTable p w x) : False := by
  have b := t.law.bounds
  have pair (s : Row) (h : s = R ∨ s = S) (hs : 0 < w s) :
      x s D = p.r D ∧
      rate p (x s) C = p.r C + p.e * x s B + p.g * x s F := by
    have zC := t.absent s hs C (by rcases h with rfl | rfl <;> decide)
    have zE := t.absent s hs E (by rcases h with rfl | rfl <;> decide)
    have d := (t.resident s hs D (by rcases h with rfl | rfl <;> decide)).2
    simp [rate,zC,zE] at d
    exact ⟨(sub_eq_zero.mp d).symm,by simp [rate,zC,zE]⟩
  have pD : p.r D - average w (fun s => x s D) = 0 := by
    have h := average_affine t.law.nonneg b.posP (z := fun s => x s D)
      (x := fun _ => 0) (y := fun _ => 0) (a := p.r D) (b := 0) (c := 0)
      (fun s r hs => by simpa using (pair s r hs).1)
    simp only [zero_mul,add_zero] at h
    exact sub_eq_zero.mpr h.symm
  have pC : average w (fun s => rate p (x s) C) =
      p.r C + p.e * average w (fun s => x s B) + p.g * average w (fun s => x s F) :=
    average_affine t.law.nonneg b.posP (fun s r hs => (pair s r hs).2)
  have pE : average w (fun s => reducedE p (x s)) =
      p.r E + p.j * average w (fun s => x s A) + p.k * average w (fun s => x s D) :=
    average_affine t.law.nonneg b.posP (fun _ _ _ => rfl)
  have nn (i : Species) : 0 ≤ average w (fun s => x s i) :=
    average_nonneg t.law.nonneg b.posP (fun s _ hs => t.nn s hs i)
  have ua := t.resident U b.posU A (by decide)
  have uc := t.resident U b.posU C (by decide)
  have ue := t.resident U b.posU E (by decide)
  have vc := t.resident V b.posV C (by decide)
  have vd := t.resident V b.posV D (by decide)
  have ve := t.resident V b.posV E (by decide)
  have ld := t.resident L b.posL D (by decide)
  have lf := t.resident L b.posL F (by decide)
  have wf := t.resident W b.posW F (by decide)
  have zuB := t.absent U b.posU B (by decide)
  have zuD := t.absent U b.posU D (by decide)
  have zuF := t.absent U b.posU F (by decide)
  have zvA := t.absent V b.posV A (by decide)
  have zvB := t.absent V b.posV B (by decide)
  have zvF := t.absent V b.posV F (by decide)
  have zlA := t.absent L b.posL A (by decide)
  have zlB := t.absent L b.posL B (by decide)
  have zlE := t.absent L b.posL E (by decide)
  have zwC := t.absent W b.posW C (by decide)
  have zwD := t.absent W b.posW D (by decide)
  refine Joint60Ratios.excludes
    (rA := p.r A) (rC := p.r C) (rD := p.r D) (rE := p.r E) (rF := p.r F)
    (CV := x V C) (EV := x V E) (CL := x L C) (EW := x W E)
    p.ha p.hb p.hc p.he p.hf p.hg p.hh p.hi p.hj p.hk p.hl p.hm p.hn
    ua.1 uc.1 ue.1 vd.1 ld.1.le lf.1 (t.nn W b.posW B) wf.1 (nn A) (nn B) (nn F)
    ?_ ?_ ?_ vd.2 ?_ ?_ ?_ ?_ pD
    ?_ ?_ ?_ pC ?_ ?_ pE ?_ ?_ ?_
    b.posU b.posV b.posW b.posL b.posP b.massA b.massC b.massD t.mass b.massF
  · simpa [rate,zuD,zuF] using ua.2
  · simpa [rate,zuB,zuF] using uc.2
  · simpa [rate,zvB,zvF] using vc.2
  · simpa [rate,zvA,zvB,zvF] using ve.2
  · simpa [rate,zlE] using ld.2
  · simpa [rate,zlB] using lf.2
  · simpa [rate,zwC,zwD] using wf.2
  · simp [rate,zlA,zlE]
  · simp [rate,zvA,zvF]
  · simp [rate,zwC]
  · simp [rate,zuD]
  · simp [rate,zwC,zwD]
  · simp [reducedE,zlA]
  · simp [rate,zvB,zvF]
  · simp [rate,zuB,zuD,zuF]

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``RatioTable.reduced, ``RatioTable.mass, ``ratios] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.ExtraCB
