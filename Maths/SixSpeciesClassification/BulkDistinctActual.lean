import Maths.SixSpeciesClassification.BulkDistinctResidents
import Maths.SixSpeciesClassification.BulkDistinctConditional

/-! Actual physical faces and their original mixture weights. -/
namespace Maths.SixSpeciesClassification.BulkDistinct
open Parameters

structure ActualCore (z : Parameters) where
  (A B C D : State)
  physicalA : FacePhysical z 26 A
  physicalB : FacePhysical z 28 B
  physicalC : FacePhysical z 37 C
  physicalD : FacePhysical z 44 D
  gainA0 : 0<growth z A 0
  gainA5 : 0<growth z A 5
  gainB0 : 0<growth z B 0
  gainB1 : 0<growth z B 1
  gainC3 : 0<growth z C 3
  gainD4 : 0<growth z D 4

def commonDen (z : Parameters) := z.Q*z.R*z.P*z.VD
def scaleA (z : Parameters) (w : ℝ) := w*z.R*z.P*z.VD
def scaleB (z : Parameters) (w : ℝ) := w*z.Q*z.P*z.VD
def scaleC (z : Parameters) (w : ℝ) := w*z.Q*z.R*z.VD
def scaleD (z : Parameters) (w : ℝ) := w*z.Q*z.R*z.P
def scaleF (z : Parameters) (w : ℝ) := w*z.R*z.P*z.VD
def scaleE (z : Parameters) (w : ℝ) := w*z.R*z.VD

theorem commonDen_pos {z : Parameters} (hz : Positives z) : 0<commonDen z := by
  have := Q_pos hz; have := R_pos hz; have := P_pos hz; have := VD_pos hz
  dsimp [commonDen]; positivity

theorem scaleA_pos {z : Parameters} (hz : Positives z) {w : ℝ} (hw : 0<w) : 0<scaleA z w := by
  have := Q_pos hz; have := R_pos hz; have := P_pos hz; have := VD_pos hz
  dsimp [scaleA]; positivity

theorem scaleB_pos {z : Parameters} (hz : Positives z) {w : ℝ} (hw : 0<w) : 0<scaleB z w := by
  have := Q_pos hz; have := R_pos hz; have := P_pos hz; have := VD_pos hz
  dsimp [scaleB]; positivity

theorem scaleC_pos {z : Parameters} (hz : Positives z) {w : ℝ} (hw : 0<w) : 0<scaleC z w := by
  have := Q_pos hz; have := R_pos hz; have := P_pos hz; have := VD_pos hz
  dsimp [scaleC]; positivity

theorem scaleD_pos {z : Parameters} (hz : Positives z) {w : ℝ} (hw : 0<w) : 0<scaleD z w := by
  have := Q_pos hz; have := R_pos hz; have := P_pos hz; have := VD_pos hz
  dsimp [scaleD]; positivity

theorem scaleF_pos {z : Parameters} (hz : Positives z) {w : ℝ} (hw : 0<w) : 0<scaleF z w := by
  have := Q_pos hz; have := R_pos hz; have := P_pos hz; have := VD_pos hz
  dsimp [scaleF]; positivity

theorem scaleE_pos {z : Parameters} (hz : Positives z) {w : ℝ} (hw : 0<w) : 0<scaleE z w := by
  have := Q_pos hz; have := R_pos hz; have := P_pos hz; have := VD_pos hz
  dsimp [scaleE]; positivity

theorem ActualCore.numerators {z : Parameters} (v : ActualCore z) (hz : Positives z) :
    0<z.A0n ∧ 0<z.A5n ∧ 0<z.B0n ∧ 0<z.C3n ∧ 0<z.D4n ∧ 0<z.C2n ∧ 0<z.D2n := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [←growth26_0 v.physicalA]
    exact mul_pos (Q_pos hz) v.gainA0
  · rw [←growth26_5 v.physicalA]
    exact mul_pos (Q_pos hz) v.gainA5
  · rw [←growth28_0 v.physicalB]
    exact mul_pos (R_pos hz) v.gainB0
  · rw [←growth37_3 v.physicalC]
    exact mul_pos (P_pos hz) v.gainC3
  · rw [←growth44_4 v.physicalD]
    exact mul_pos (VD_pos hz) v.gainD4
  · rw [←coordinate37_2 v.physicalC]
    exact mul_pos (P_pos hz) (v.physicalC.positive 2 (by decide))
  · rw [←coordinate44_2 v.physicalD]
    exact mul_pos (VD_pos hz) (v.physicalD.positive 2 (by decide))

theorem actual_row_F_0 {z : Parameters} (v : ActualCore z)
    (F : State) (hF : FacePhysical z 50 F)
    (wa wb wc wd wf : ℝ) :
    commonDen z*(wa*growth z v.A 0 + wb*growth z v.B 0 + wc*growth z v.C 0 + wd*growth z v.D 0 + wf*growth z F 0) = (z.A0n)*scaleA z wa + (z.B0n)*scaleB z wb + (-z.D0n)*scaleD z wd + (z.F0n)*scaleF z wf := by
  have hA0 := growth26_0 v.physicalA
  have hB0 := growth28_0 v.physicalB
  have hC0 := growth37_0 v.physicalC
  have hD0 := growth44_0 v.physicalD
  have hF0 := growth50_0 hF
  dsimp [commonDen,scaleA,scaleB,scaleC,scaleD,scaleF,scaleE]
  linear_combination (wa*z.R*z.P*z.VD)*hA0 + (wb*z.Q*z.P*z.VD)*hB0 + (wc*z.Q*z.R*z.VD)*hC0 + (wd*z.Q*z.R*z.P)*hD0 + (wf*z.R*z.P*z.VD)*hF0

theorem actual_row_F_2 {z : Parameters} (v : ActualCore z)
    (F : State) (hF : FacePhysical z 50 F)
    (wa wb wc wd wf : ℝ) :
    commonDen z*(wa*growth z v.A 2 + wb*growth z v.B 2 + wc*growth z v.C 2 + wd*growth z v.D 2 + wf*growth z F 2) = (-z.A2n)*scaleA z wa + (z.F2n)*scaleF z wf := by
  have hA2 := growth26_2 v.physicalA
  have hB2 := growth28_2 v.physicalB
  have hC2 := growth37_2 v.physicalC
  have hD2 := growth44_2 v.physicalD
  have hF2 := growth50_2 hF
  dsimp [commonDen,scaleA,scaleB,scaleC,scaleD,scaleF,scaleE]
  linear_combination (wa*z.R*z.P*z.VD)*hA2 + (wb*z.Q*z.P*z.VD)*hB2 + (wc*z.Q*z.R*z.VD)*hC2 + (wd*z.Q*z.R*z.P)*hD2 + (wf*z.R*z.P*z.VD)*hF2

theorem actual_row_F_3 {z : Parameters} (v : ActualCore z)
    (F : State) (hF : FacePhysical z 50 F)
    (wa wb wc wd wf : ℝ) :
    commonDen z*(wa*growth z v.A 3 + wb*growth z v.B 3 + wc*growth z v.C 3 + wd*growth z v.D 3 + wf*growth z F 3) = (z.C3n)*scaleC z wc + (-z.F3n)*scaleF z wf := by
  have hA3 := growth26_3 v.physicalA
  have hB3 := growth28_3 v.physicalB
  have hC3 := growth37_3 v.physicalC
  have hD3 := growth44_3 v.physicalD
  have hF3 := growth50_3 hF
  dsimp [commonDen,scaleA,scaleB,scaleC,scaleD,scaleF,scaleE]
  linear_combination (wa*z.R*z.P*z.VD)*hA3 + (wb*z.Q*z.P*z.VD)*hB3 + (wc*z.Q*z.R*z.VD)*hC3 + (wd*z.Q*z.R*z.P)*hD3 + (wf*z.R*z.P*z.VD)*hF3

theorem actual_row_F_4 {z : Parameters} (v : ActualCore z)
    (F : State) (hF : FacePhysical z 50 F)
    (wa wb wc wd wf : ℝ) :
    commonDen z*(wa*growth z v.A 4 + wb*growth z v.B 4 + wc*growth z v.C 4 + wd*growth z v.D 4 + wf*growth z F 4) = (-z.C4n)*scaleC z wc + (z.D4n)*scaleD z wd := by
  have hA4 := growth26_4 v.physicalA
  have hB4 := growth28_4 v.physicalB
  have hC4 := growth37_4 v.physicalC
  have hD4 := growth44_4 v.physicalD
  have hF4 := growth50_4 hF
  dsimp [commonDen,scaleA,scaleB,scaleC,scaleD,scaleF,scaleE]
  linear_combination (wa*z.R*z.P*z.VD)*hA4 + (wb*z.Q*z.P*z.VD)*hB4 + (wc*z.Q*z.R*z.VD)*hC4 + (wd*z.Q*z.R*z.P)*hD4 + (wf*z.R*z.P*z.VD)*hF4

theorem actual_row_F_5 {z : Parameters} (v : ActualCore z)
    (F : State) (hF : FacePhysical z 50 F)
    (wa wb wc wd wf : ℝ) :
    commonDen z*(wa*growth z v.A 5 + wb*growth z v.B 5 + wc*growth z v.C 5 + wd*growth z v.D 5 + wf*growth z F 5) = (z.A5n)*scaleA z wa + (-z.B5n)*scaleB z wb := by
  have hA5 := growth26_5 v.physicalA
  have hB5 := growth28_5 v.physicalB
  have hC5 := growth37_5 v.physicalC
  have hD5 := growth44_5 v.physicalD
  have hF5 := growth50_5 hF
  dsimp [commonDen,scaleA,scaleB,scaleC,scaleD,scaleF,scaleE]
  linear_combination (wa*z.R*z.P*z.VD)*hA5 + (wb*z.Q*z.P*z.VD)*hB5 + (wc*z.Q*z.R*z.VD)*hC5 + (wd*z.Q*z.R*z.P)*hD5 + (wf*z.R*z.P*z.VD)*hF5

theorem actual_row_E_0 {z : Parameters} (v : ActualCore z)
    (E : State) (hE : FacePhysical z 51 E)
    (wa wb wc wd we : ℝ) :
    commonDen z*(wa*growth z v.A 0 + wb*growth z v.B 0 + wc*growth z v.C 0 + wd*growth z v.D 0 + we*growth z E 0) = (z.A0n)*scaleA z wa + (z.B0n)*scaleB z wb + (-z.D0n)*scaleD z wd := by
  have hA0 := growth26_0 v.physicalA
  have hB0 := growth28_0 v.physicalB
  have hC0 := growth37_0 v.physicalC
  have hD0 := growth44_0 v.physicalD
  have hE0 := growth51_0 hE
  dsimp [commonDen,scaleA,scaleB,scaleC,scaleD,scaleF,scaleE]
  linear_combination (wa*z.R*z.P*z.VD)*hA0 + (wb*z.Q*z.P*z.VD)*hB0 + (wc*z.Q*z.R*z.VD)*hC0 + (wd*z.Q*z.R*z.P)*hD0 + (we*z.R*z.VD)*hE0

theorem actual_row_E_2 {z : Parameters} (v : ActualCore z)
    (E : State) (hE : FacePhysical z 51 E)
    (wa wb wc wd we : ℝ) :
    commonDen z*(wa*growth z v.A 2 + wb*growth z v.B 2 + wc*growth z v.C 2 + wd*growth z v.D 2 + we*growth z E 2) = (-z.A2n)*scaleA z wa + (z.E2n)*scaleE z we := by
  have hA2 := growth26_2 v.physicalA
  have hB2 := growth28_2 v.physicalB
  have hC2 := growth37_2 v.physicalC
  have hD2 := growth44_2 v.physicalD
  have hE2 := growth51_2 hE
  dsimp [commonDen,scaleA,scaleB,scaleC,scaleD,scaleF,scaleE]
  linear_combination (wa*z.R*z.P*z.VD)*hA2 + (wb*z.Q*z.P*z.VD)*hB2 + (wc*z.Q*z.R*z.VD)*hC2 + (wd*z.Q*z.R*z.P)*hD2 + (we*z.R*z.VD)*hE2

theorem actual_row_E_3 {z : Parameters} (v : ActualCore z)
    (E : State) (hE : FacePhysical z 51 E)
    (wa wb wc wd we : ℝ) :
    commonDen z*(wa*growth z v.A 3 + wb*growth z v.B 3 + wc*growth z v.C 3 + wd*growth z v.D 3 + we*growth z E 3) = (z.C3n)*scaleC z wc + (-z.E3n)*scaleE z we := by
  have hA3 := growth26_3 v.physicalA
  have hB3 := growth28_3 v.physicalB
  have hC3 := growth37_3 v.physicalC
  have hD3 := growth44_3 v.physicalD
  have hE3 := growth51_3 hE
  dsimp [commonDen,scaleA,scaleB,scaleC,scaleD,scaleF,scaleE]
  linear_combination (wa*z.R*z.P*z.VD)*hA3 + (wb*z.Q*z.P*z.VD)*hB3 + (wc*z.Q*z.R*z.VD)*hC3 + (wd*z.Q*z.R*z.P)*hD3 + (we*z.R*z.VD)*hE3

theorem actual_row_E_4 {z : Parameters} (v : ActualCore z)
    (E : State) (hE : FacePhysical z 51 E)
    (wa wb wc wd we : ℝ) :
    commonDen z*(wa*growth z v.A 4 + wb*growth z v.B 4 + wc*growth z v.C 4 + wd*growth z v.D 4 + we*growth z E 4) = (-z.C4n)*scaleC z wc + (z.D4n)*scaleD z wd := by
  have hA4 := growth26_4 v.physicalA
  have hB4 := growth28_4 v.physicalB
  have hC4 := growth37_4 v.physicalC
  have hD4 := growth44_4 v.physicalD
  have hE4 := growth51_4 hE
  dsimp [commonDen,scaleA,scaleB,scaleC,scaleD,scaleF,scaleE]
  linear_combination (wa*z.R*z.P*z.VD)*hA4 + (wb*z.Q*z.P*z.VD)*hB4 + (wc*z.Q*z.R*z.VD)*hC4 + (wd*z.Q*z.R*z.P)*hD4 + (we*z.R*z.VD)*hE4

theorem actual_row_E_5 {z : Parameters} (v : ActualCore z)
    (E : State) (hE : FacePhysical z 51 E)
    (wa wb wc wd we : ℝ) :
    commonDen z*(wa*growth z v.A 5 + wb*growth z v.B 5 + wc*growth z v.C 5 + wd*growth z v.D 5 + we*growth z E 5) = (z.A5n)*scaleA z wa + (-z.B5n)*scaleB z wb := by
  have hA5 := growth26_5 v.physicalA
  have hB5 := growth28_5 v.physicalB
  have hC5 := growth37_5 v.physicalC
  have hD5 := growth44_5 v.physicalD
  have hE5 := growth51_5 hE
  dsimp [commonDen,scaleA,scaleB,scaleC,scaleD,scaleF,scaleE]
  linear_combination (wa*z.R*z.P*z.VD)*hA5 + (wb*z.Q*z.P*z.VD)*hB5 + (wc*z.Q*z.R*z.VD)*hC5 + (wd*z.Q*z.R*z.P)*hD5 + (we*z.R*z.VD)*hE5

theorem actual_row_FE_0 {z : Parameters} (v : ActualCore z)
    (F : State) (hF : FacePhysical z 50 F)
    (E : State) (hE : FacePhysical z 51 E)
    (wa wb wc wd wf we : ℝ) :
    commonDen z*(wa*growth z v.A 0 + wb*growth z v.B 0 + wc*growth z v.C 0 + wd*growth z v.D 0 + wf*growth z F 0 + we*growth z E 0) = (z.A0n)*scaleA z wa + (z.B0n)*scaleB z wb + (-z.D0n)*scaleD z wd + (z.F0n)*scaleF z wf := by
  have hA0 := growth26_0 v.physicalA
  have hB0 := growth28_0 v.physicalB
  have hC0 := growth37_0 v.physicalC
  have hD0 := growth44_0 v.physicalD
  have hF0 := growth50_0 hF
  have hE0 := growth51_0 hE
  dsimp [commonDen,scaleA,scaleB,scaleC,scaleD,scaleF,scaleE]
  linear_combination (wa*z.R*z.P*z.VD)*hA0 + (wb*z.Q*z.P*z.VD)*hB0 + (wc*z.Q*z.R*z.VD)*hC0 + (wd*z.Q*z.R*z.P)*hD0 + (wf*z.R*z.P*z.VD)*hF0 + (we*z.R*z.VD)*hE0

theorem actual_row_FE_2 {z : Parameters} (v : ActualCore z)
    (F : State) (hF : FacePhysical z 50 F)
    (E : State) (hE : FacePhysical z 51 E)
    (wa wb wc wd wf we : ℝ) :
    commonDen z*(wa*growth z v.A 2 + wb*growth z v.B 2 + wc*growth z v.C 2 + wd*growth z v.D 2 + wf*growth z F 2 + we*growth z E 2) = (-z.A2n)*scaleA z wa + (z.F2n)*scaleF z wf + (z.E2n)*scaleE z we := by
  have hA2 := growth26_2 v.physicalA
  have hB2 := growth28_2 v.physicalB
  have hC2 := growth37_2 v.physicalC
  have hD2 := growth44_2 v.physicalD
  have hF2 := growth50_2 hF
  have hE2 := growth51_2 hE
  dsimp [commonDen,scaleA,scaleB,scaleC,scaleD,scaleF,scaleE]
  linear_combination (wa*z.R*z.P*z.VD)*hA2 + (wb*z.Q*z.P*z.VD)*hB2 + (wc*z.Q*z.R*z.VD)*hC2 + (wd*z.Q*z.R*z.P)*hD2 + (wf*z.R*z.P*z.VD)*hF2 + (we*z.R*z.VD)*hE2

theorem actual_row_FE_3 {z : Parameters} (v : ActualCore z)
    (F : State) (hF : FacePhysical z 50 F)
    (E : State) (hE : FacePhysical z 51 E)
    (wa wb wc wd wf we : ℝ) :
    commonDen z*(wa*growth z v.A 3 + wb*growth z v.B 3 + wc*growth z v.C 3 + wd*growth z v.D 3 + wf*growth z F 3 + we*growth z E 3) = (z.C3n)*scaleC z wc + (-z.F3n)*scaleF z wf + (-z.E3n)*scaleE z we := by
  have hA3 := growth26_3 v.physicalA
  have hB3 := growth28_3 v.physicalB
  have hC3 := growth37_3 v.physicalC
  have hD3 := growth44_3 v.physicalD
  have hF3 := growth50_3 hF
  have hE3 := growth51_3 hE
  dsimp [commonDen,scaleA,scaleB,scaleC,scaleD,scaleF,scaleE]
  linear_combination (wa*z.R*z.P*z.VD)*hA3 + (wb*z.Q*z.P*z.VD)*hB3 + (wc*z.Q*z.R*z.VD)*hC3 + (wd*z.Q*z.R*z.P)*hD3 + (wf*z.R*z.P*z.VD)*hF3 + (we*z.R*z.VD)*hE3

theorem actual_row_FE_4 {z : Parameters} (v : ActualCore z)
    (F : State) (hF : FacePhysical z 50 F)
    (E : State) (hE : FacePhysical z 51 E)
    (wa wb wc wd wf we : ℝ) :
    commonDen z*(wa*growth z v.A 4 + wb*growth z v.B 4 + wc*growth z v.C 4 + wd*growth z v.D 4 + wf*growth z F 4 + we*growth z E 4) = (-z.C4n)*scaleC z wc + (z.D4n)*scaleD z wd := by
  have hA4 := growth26_4 v.physicalA
  have hB4 := growth28_4 v.physicalB
  have hC4 := growth37_4 v.physicalC
  have hD4 := growth44_4 v.physicalD
  have hF4 := growth50_4 hF
  have hE4 := growth51_4 hE
  dsimp [commonDen,scaleA,scaleB,scaleC,scaleD,scaleF,scaleE]
  linear_combination (wa*z.R*z.P*z.VD)*hA4 + (wb*z.Q*z.P*z.VD)*hB4 + (wc*z.Q*z.R*z.VD)*hC4 + (wd*z.Q*z.R*z.P)*hD4 + (wf*z.R*z.P*z.VD)*hF4 + (we*z.R*z.VD)*hE4

theorem actual_row_FE_5 {z : Parameters} (v : ActualCore z)
    (F : State) (hF : FacePhysical z 50 F)
    (E : State) (hE : FacePhysical z 51 E)
    (wa wb wc wd wf we : ℝ) :
    commonDen z*(wa*growth z v.A 5 + wb*growth z v.B 5 + wc*growth z v.C 5 + wd*growth z v.D 5 + wf*growth z F 5 + we*growth z E 5) = (z.A5n)*scaleA z wa + (-z.B5n)*scaleB z wb := by
  have hA5 := growth26_5 v.physicalA
  have hB5 := growth28_5 v.physicalB
  have hC5 := growth37_5 v.physicalC
  have hD5 := growth44_5 v.physicalD
  have hF5 := growth50_5 hF
  have hE5 := growth51_5 hE
  dsimp [commonDen,scaleA,scaleB,scaleC,scaleD,scaleF,scaleE]
  linear_combination (wa*z.R*z.P*z.VD)*hA5 + (wb*z.Q*z.P*z.VD)*hB5 + (wc*z.Q*z.R*z.VD)*hC5 + (wd*z.Q*z.R*z.P)*hD5 + (wf*z.R*z.P*z.VD)*hF5 + (we*z.R*z.VD)*hE5

namespace Internal

theorem matrix_F_exclusion (z : Parameters) (hz : Positives z) (hscalar : ScalarGap z)
    (v : ActualCore z) (F : State) (hF : FacePhysical z 50 F)
    (hgain : 0<growth z F 2) (wa wb wc wd wf : ℝ)
    (hwa : 0<wa) (hwb : 0<wb) (hwc : 0<wc) (hwd : 0<wd) (hwf : 0<wf)
    (hsat : ∀ i : Fin 6, wa*growth z v.A i + wb*growth z v.B i + wc*growth z v.C i + wd*growth z v.D i + wf*growth z F i≤0) : False := by
  rcases v.numerators hz with ⟨hA0,hA5,hB0,hC3,hD4,hC2,hD2⟩
  have hG2 : 0<z.F2n := by
    rw [←growth50_2 hF]
    exact mul_pos (Q_pos hz) hgain
  apply numerator_F_exclusion z hz hscalar hC2 hD2 hA0 hA5 hB0 hC3 hD4 hG2
    (scaleA z wa) (scaleB z wb) (scaleC z wc) (scaleD z wd) (scaleF z wf)
    (scaleA_pos hz hwa) (scaleB_pos hz hwb) (scaleC_pos hz hwc) (scaleD_pos hz hwd) (scaleF_pos hz hwf)
  · have hh := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (commonDen_pos hz)) (hsat 0)
    rw [actual_row_F_0 v F hF wa wb wc wd wf] at hh
    linarith only [hh]
  · have hh := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (commonDen_pos hz)) (hsat 2)
    rw [actual_row_F_2 v F hF wa wb wc wd wf] at hh
    linarith only [hh]
  · have hh := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (commonDen_pos hz)) (hsat 3)
    rw [actual_row_F_3 v F hF wa wb wc wd wf] at hh
    linarith only [hh]
  · have hh := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (commonDen_pos hz)) (hsat 4)
    rw [actual_row_F_4 v F hF wa wb wc wd wf] at hh
    linarith only [hh]
  · have hh := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (commonDen_pos hz)) (hsat 5)
    rw [actual_row_F_5 v F hF wa wb wc wd wf] at hh
    linarith only [hh]

theorem matrix_E_exclusion (z : Parameters) (hz : Positives z) (hscalar : ScalarGap z)
    (v : ActualCore z) (E : State) (hE : FacePhysical z 51 E)
    (hgain : 0<growth z E 2) (wa wb wc wd we : ℝ)
    (hwa : 0<wa) (hwb : 0<wb) (hwc : 0<wc) (hwd : 0<wd) (hwe : 0<we)
    (hsat : ∀ i : Fin 6, wa*growth z v.A i + wb*growth z v.B i + wc*growth z v.C i + wd*growth z v.D i + we*growth z E i≤0) : False := by
  rcases v.numerators hz with ⟨hA0,hA5,hB0,hC3,hD4,hC2,hD2⟩
  have hG2 : 0<z.E2n := by
    rw [←growth51_2 hE]
    exact mul_pos (mul_pos (P_pos hz) (Q_pos hz)) hgain
  apply numerator_E_exclusion z hz hscalar hC2 hD2 hA0 hA5 hB0 hC3 hD4 hG2
    (scaleA z wa) (scaleB z wb) (scaleC z wc) (scaleD z wd) (scaleE z we)
    (scaleA_pos hz hwa) (scaleB_pos hz hwb) (scaleC_pos hz hwc) (scaleD_pos hz hwd) (scaleE_pos hz hwe)
  · have hh := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (commonDen_pos hz)) (hsat 0)
    rw [actual_row_E_0 v E hE wa wb wc wd we] at hh
    linarith only [hh]
  · have hh := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (commonDen_pos hz)) (hsat 2)
    rw [actual_row_E_2 v E hE wa wb wc wd we] at hh
    linarith only [hh]
  · have hh := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (commonDen_pos hz)) (hsat 3)
    rw [actual_row_E_3 v E hE wa wb wc wd we] at hh
    linarith only [hh]
  · have hh := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (commonDen_pos hz)) (hsat 4)
    rw [actual_row_E_4 v E hE wa wb wc wd we] at hh
    linarith only [hh]
  · have hh := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (commonDen_pos hz)) (hsat 5)
    rw [actual_row_E_5 v E hE wa wb wc wd we] at hh
    linarith only [hh]

end Internal
end Maths.SixSpeciesClassification.BulkDistinct
