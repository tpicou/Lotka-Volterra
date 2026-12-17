import Maths.SixSpeciesClassification.GrowthRowCertificate

/-! All missing-species elimination rows for the literal Profile A matrix.
The producer is untrusted: each exact row identity and coefficient sign is
proved in Lean, with no arithmetic oracle or native evaluation. -/
namespace Maths.SixSpeciesClassification.ProfileARowCertificates
open ProfileAExclusion ProfileARealization GrowthRowCertificate
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

def maskFace (mask : Nat) : ProfileAFormalFaces.Face :=
  Finset.univ.filter (ProfileACanonical.present mask)

def literal (p : Parameters) : Interaction :=
  !![-1, 0, 0, 0, p.e, (-1 * p.d);
    0, -1, 0, 0, 0, p.j;
    0, 0, -1, (-1 * p.l), 0, (-1 * p.k);
    0, p.i, 0, -1, p.h, 0;
    0, 0, p.g, (-1 * p.f), -1, 0;
    p.a, (-1 * p.b), p.c, 0, 0, -1]

theorem literal_eq (p : Parameters) : literal p = ProfileACanonical.canonicalMatrix p := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [literal,ProfileACanonical.canonicalMatrix,ProfileACanonical.sigma,ProfileAMatrix.matrix]

private def certificate0_0 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 0) 0 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![-1,0,0,0,p.e,(-1 * p.d)]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns0_0 : Fin 6 → CoefficientSign := ![.positive,.zero,.zero,.zero,.zero,.zero]

private theorem rateCorrect0_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns0_0 j) ((certificate0_0 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns0_0 : Fin 6 → CoefficientSign := ![.negative,.zero,.zero,.zero,.positive,.negative]

private theorem numeratorCorrect0_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns0_0 j) ((certificate0_0 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.e)
    suffices hh : HasSign .positive (p.e) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.e : ℝ)
    positivity
  · change HasSign .negative ((-1 * p.d))
    suffices hh : HasSign .negative ((-1 * p.d)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.d) : ℝ) < 0
    have hp : 0 < (p.d : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate0_1 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 0) 1 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,-1,0,0,0,p.j]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns0_1 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.zero,.zero,.zero]

private theorem rateCorrect0_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns0_1 j) ((certificate0_1 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns0_1 : Fin 6 → CoefficientSign := ![.zero,.negative,.zero,.zero,.zero,.positive]

private theorem numeratorCorrect0_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns0_1 j) ((certificate0_1 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.j)
    suffices hh : HasSign .positive (p.j) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.j : ℝ)
    positivity

private def certificate0_2 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 0) 2 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,0,-1,(-1 * p.l),0,(-1 * p.k)]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns0_2 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.zero,.zero,.zero]

private theorem rateCorrect0_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns0_2 j) ((certificate0_2 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns0_2 : Fin 6 → CoefficientSign := ![.zero,.zero,.negative,.negative,.zero,.negative]

private theorem numeratorCorrect0_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns0_2 j) ((certificate0_2 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .negative ((-1 * p.l))
    suffices hh : HasSign .negative ((-1 * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.l) : ℝ) < 0
    have hp : 0 < (p.l : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.k))
    suffices hh : HasSign .negative ((-1 * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.k) : ℝ) < 0
    have hp : 0 < (p.k : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate0_3 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 0) 3 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,p.i,0,-1,p.h,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns0_3 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.positive,.zero,.zero]

private theorem rateCorrect0_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns0_3 j) ((certificate0_3 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns0_3 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.negative,.positive,.zero]

private theorem numeratorCorrect0_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns0_3 j) ((certificate0_3 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.i)
    suffices hh : HasSign .positive (p.i) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.i : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .positive (p.h)
    suffices hh : HasSign .positive (p.h) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.h : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate0_4 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 0) 4 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,0,p.g,(-1 * p.f),-1,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns0_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.zero,.positive,.zero]

private theorem rateCorrect0_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns0_4 j) ((certificate0_4 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns0_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.negative,.negative,.zero]

private theorem numeratorCorrect0_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns0_4 j) ((certificate0_4 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.g)
    suffices hh : HasSign .positive (p.g) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.g : ℝ)
    positivity
  · change HasSign .negative ((-1 * p.f))
    suffices hh : HasSign .negative ((-1 * p.f)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.f) : ℝ) < 0
    have hp : 0 < (p.f : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate0_5 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 0) 5 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![p.a,(-1 * p.b),p.c,0,0,-1]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns0_5 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.zero,.zero,.positive]

private theorem rateCorrect0_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns0_5 j) ((certificate0_5 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity

private def numeratorSigns0_5 : Fin 6 → CoefficientSign := ![.positive,.negative,.positive,.zero,.zero,.negative]

private theorem numeratorCorrect0_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns0_5 j) ((certificate0_5 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive (p.a)
    suffices hh : HasSign .positive (p.a) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.a : ℝ)
    positivity
  · change HasSign .negative ((-1 * p.b))
    suffices hh : HasSign .negative ((-1 * p.b)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.b) : ℝ) < 0
    have hp : 0 < (p.b : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive (p.c)
    suffices hh : HasSign .positive (p.c) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.c : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring

private def certificate1_1 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 1) 1 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,-1,0,0,0,p.j]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns1_1 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.zero,.zero,.zero]

private theorem rateCorrect1_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns1_1 j) ((certificate1_1 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns1_1 : Fin 6 → CoefficientSign := ![.zero,.negative,.zero,.zero,.zero,.positive]

private theorem numeratorCorrect1_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns1_1 j) ((certificate1_1 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.j)
    suffices hh : HasSign .positive (p.j) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.j : ℝ)
    positivity

private def certificate1_2 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 1) 2 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,0,-1,(-1 * p.l),0,(-1 * p.k)]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns1_2 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.zero,.zero,.zero]

private theorem rateCorrect1_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns1_2 j) ((certificate1_2 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns1_2 : Fin 6 → CoefficientSign := ![.zero,.zero,.negative,.negative,.zero,.negative]

private theorem numeratorCorrect1_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns1_2 j) ((certificate1_2 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .negative ((-1 * p.l))
    suffices hh : HasSign .negative ((-1 * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.l) : ℝ) < 0
    have hp : 0 < (p.l : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.k))
    suffices hh : HasSign .negative ((-1 * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.k) : ℝ) < 0
    have hp : 0 < (p.k : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate1_3 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 1) 3 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,p.i,0,-1,p.h,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns1_3 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.positive,.zero,.zero]

private theorem rateCorrect1_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns1_3 j) ((certificate1_3 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns1_3 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.negative,.positive,.zero]

private theorem numeratorCorrect1_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns1_3 j) ((certificate1_3 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.i)
    suffices hh : HasSign .positive (p.i) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.i : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .positive (p.h)
    suffices hh : HasSign .positive (p.h) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.h : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate1_4 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 1) 4 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,0,p.g,(-1 * p.f),-1,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns1_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.zero,.positive,.zero]

private theorem rateCorrect1_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns1_4 j) ((certificate1_4 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns1_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.negative,.negative,.zero]

private theorem numeratorCorrect1_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns1_4 j) ((certificate1_4 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.g)
    suffices hh : HasSign .positive (p.g) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.g : ℝ)
    positivity
  · change HasSign .negative ((-1 * p.f))
    suffices hh : HasSign .negative ((-1 * p.f)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.f) : ℝ) < 0
    have hp : 0 < (p.f : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate1_5 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 1) 5 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![p.a,0,0,0,0,0]
  numerator := ![0,(-1 * p.b),p.c,0,(p.a * p.e),(-1 + (-1 * p.a * p.d))]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns1_5 : Fin 6 → CoefficientSign := ![.positive,.zero,.zero,.zero,.zero,.positive]

private theorem rateCorrect1_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns1_5 j) ((certificate1_5 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((0 + p.a))
    suffices hh : HasSign .positive (p.a) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.a : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity

private def numeratorSigns1_5 : Fin 6 → CoefficientSign := ![.zero,.negative,.positive,.zero,.positive,.negative]

private theorem numeratorCorrect1_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns1_5 j) ((certificate1_5 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.b))
    suffices hh : HasSign .negative ((-1 * p.b)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.b) : ℝ) < 0
    have hp : 0 < (p.b : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive (p.c)
    suffices hh : HasSign .positive (p.c) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.c : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.a * p.e))
    suffices hh : HasSign .positive ((p.a * p.e)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a * p.e) : ℝ)
    positivity
  · change HasSign .negative ((-1 + (-1 * p.a * p.d)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate2_0 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 2) 0 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![-1,0,0,0,p.e,(-1 * p.d)]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns2_0 : Fin 6 → CoefficientSign := ![.positive,.zero,.zero,.zero,.zero,.zero]

private theorem rateCorrect2_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns2_0 j) ((certificate2_0 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns2_0 : Fin 6 → CoefficientSign := ![.negative,.zero,.zero,.zero,.positive,.negative]

private theorem numeratorCorrect2_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns2_0 j) ((certificate2_0 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.e)
    suffices hh : HasSign .positive (p.e) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.e : ℝ)
    positivity
  · change HasSign .negative ((-1 * p.d))
    suffices hh : HasSign .negative ((-1 * p.d)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.d) : ℝ) < 0
    have hp : 0 < (p.d : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate2_2 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 2) 2 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,0,-1,(-1 * p.l),0,(-1 * p.k)]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns2_2 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.zero,.zero,.zero]

private theorem rateCorrect2_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns2_2 j) ((certificate2_2 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns2_2 : Fin 6 → CoefficientSign := ![.zero,.zero,.negative,.negative,.zero,.negative]

private theorem numeratorCorrect2_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns2_2 j) ((certificate2_2 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .negative ((-1 * p.l))
    suffices hh : HasSign .negative ((-1 * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.l) : ℝ) < 0
    have hp : 0 < (p.l : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.k))
    suffices hh : HasSign .negative ((-1 * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.k) : ℝ) < 0
    have hp : 0 < (p.k : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate2_3 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 2) 3 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,p.i,0,0,0,0]
  numerator := ![0,0,0,-1,p.h,(p.i * p.j)]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns2_3 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.positive,.zero,.zero]

private theorem rateCorrect2_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns2_3 j) ((certificate2_3 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.i))
    suffices hh : HasSign .positive (p.i) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.i : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns2_3 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.negative,.positive,.positive]

private theorem numeratorCorrect2_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns2_3 j) ((certificate2_3 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .positive (p.h)
    suffices hh : HasSign .positive (p.h) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.h : ℝ)
    positivity
  · change HasSign .positive ((p.i * p.j))
    suffices hh : HasSign .positive ((p.i * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.i * p.j) : ℝ)
    positivity

private def certificate2_4 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 2) 4 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,0,p.g,(-1 * p.f),-1,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns2_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.zero,.positive,.zero]

private theorem rateCorrect2_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns2_4 j) ((certificate2_4 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns2_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.negative,.negative,.zero]

private theorem numeratorCorrect2_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns2_4 j) ((certificate2_4 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.g)
    suffices hh : HasSign .positive (p.g) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.g : ℝ)
    positivity
  · change HasSign .negative ((-1 * p.f))
    suffices hh : HasSign .negative ((-1 * p.f)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.f) : ℝ) < 0
    have hp : 0 < (p.f : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate2_5 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 2) 5 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,(-1 * p.b),0,0,0,0]
  numerator := ![p.a,0,p.c,0,0,(-1 + (-1 * p.b * p.j))]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns2_5 : Fin 6 → CoefficientSign := ![.zero,.negative,.zero,.zero,.zero,.positive]

private theorem rateCorrect2_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns2_5 j) ((certificate2_5 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.b)))
    suffices hh : HasSign .negative ((-1 * p.b)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.b) : ℝ) < 0
    have hp : 0 < (p.b : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity

private def numeratorSigns2_5 : Fin 6 → CoefficientSign := ![.positive,.zero,.positive,.zero,.zero,.negative]

private theorem numeratorCorrect2_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns2_5 j) ((certificate2_5 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive (p.a)
    suffices hh : HasSign .positive (p.a) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.a : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.c)
    suffices hh : HasSign .positive (p.c) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.c : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.b * p.j)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.b * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.b * p.j)) : ℝ) < 0
    have hp : 0 < ((1 + (p.b * p.j)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate3_2 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 3) 2 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,0,-1,(-1 * p.l),0,(-1 * p.k)]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns3_2 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.zero,.zero,.zero]

private theorem rateCorrect3_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns3_2 j) ((certificate3_2 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns3_2 : Fin 6 → CoefficientSign := ![.zero,.zero,.negative,.negative,.zero,.negative]

private theorem numeratorCorrect3_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns3_2 j) ((certificate3_2 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .negative ((-1 * p.l))
    suffices hh : HasSign .negative ((-1 * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.l) : ℝ) < 0
    have hp : 0 < (p.l : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.k))
    suffices hh : HasSign .negative ((-1 * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.k) : ℝ) < 0
    have hp : 0 < (p.k : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate3_3 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 3) 3 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,p.i,0,0,0,0]
  numerator := ![0,0,0,-1,p.h,(p.i * p.j)]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns3_3 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.positive,.zero,.zero]

private theorem rateCorrect3_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns3_3 j) ((certificate3_3 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.i))
    suffices hh : HasSign .positive (p.i) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.i : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns3_3 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.negative,.positive,.positive]

private theorem numeratorCorrect3_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns3_3 j) ((certificate3_3 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .positive (p.h)
    suffices hh : HasSign .positive (p.h) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.h : ℝ)
    positivity
  · change HasSign .positive ((p.i * p.j))
    suffices hh : HasSign .positive ((p.i * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.i * p.j) : ℝ)
    positivity

private def certificate3_4 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 3) 4 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,0,p.g,(-1 * p.f),-1,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns3_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.zero,.positive,.zero]

private theorem rateCorrect3_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns3_4 j) ((certificate3_4 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns3_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.negative,.negative,.zero]

private theorem numeratorCorrect3_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns3_4 j) ((certificate3_4 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.g)
    suffices hh : HasSign .positive (p.g) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.g : ℝ)
    positivity
  · change HasSign .negative ((-1 * p.f))
    suffices hh : HasSign .negative ((-1 * p.f)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.f) : ℝ) < 0
    have hp : 0 < (p.f : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate3_5 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 3) 5 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![p.a,(-1 * p.b),0,0,0,0]
  numerator := ![0,0,p.c,0,(p.a * p.e),(-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j))]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ]
    ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns3_5 : Fin 6 → CoefficientSign := ![.positive,.negative,.zero,.zero,.zero,.positive]

private theorem rateCorrect3_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns3_5 j) ((certificate3_5 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((0 + p.a))
    suffices hh : HasSign .positive (p.a) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.a : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.b)))
    suffices hh : HasSign .negative ((-1 * p.b)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.b) : ℝ) < 0
    have hp : 0 < (p.b : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity

private def numeratorSigns3_5 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.zero,.positive,.negative]

private theorem numeratorCorrect3_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns3_5 j) ((certificate3_5 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.c)
    suffices hh : HasSign .positive (p.c) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.c : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.a * p.e))
    suffices hh : HasSign .positive ((p.a * p.e)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a * p.e) : ℝ)
    positivity
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.b * p.j)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate4_0 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 4) 0 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![-1,0,0,0,p.e,(-1 * p.d)]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns4_0 : Fin 6 → CoefficientSign := ![.positive,.zero,.zero,.zero,.zero,.zero]

private theorem rateCorrect4_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns4_0 j) ((certificate4_0 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns4_0 : Fin 6 → CoefficientSign := ![.negative,.zero,.zero,.zero,.positive,.negative]

private theorem numeratorCorrect4_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns4_0 j) ((certificate4_0 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.e)
    suffices hh : HasSign .positive (p.e) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.e : ℝ)
    positivity
  · change HasSign .negative ((-1 * p.d))
    suffices hh : HasSign .negative ((-1 * p.d)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.d) : ℝ) < 0
    have hp : 0 < (p.d : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate4_1 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 4) 1 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,-1,0,0,0,p.j]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns4_1 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.zero,.zero,.zero]

private theorem rateCorrect4_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns4_1 j) ((certificate4_1 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns4_1 : Fin 6 → CoefficientSign := ![.zero,.negative,.zero,.zero,.zero,.positive]

private theorem numeratorCorrect4_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns4_1 j) ((certificate4_1 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.j)
    suffices hh : HasSign .positive (p.j) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.j : ℝ)
    positivity

private def certificate4_3 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 4) 3 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,p.i,0,-1,p.h,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns4_3 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.positive,.zero,.zero]

private theorem rateCorrect4_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns4_3 j) ((certificate4_3 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns4_3 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.negative,.positive,.zero]

private theorem numeratorCorrect4_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns4_3 j) ((certificate4_3 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.i)
    suffices hh : HasSign .positive (p.i) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.i : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .positive (p.h)
    suffices hh : HasSign .positive (p.h) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.h : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate4_4 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 4) 4 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,p.g,0,0,0]
  numerator := ![0,0,0,((-1 * p.f) + (-1 * p.g * p.l)),-1,(-1 * p.g * p.k)]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns4_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.zero,.positive,.zero]

private theorem rateCorrect4_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns4_4 j) ((certificate4_4 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.g))
    suffices hh : HasSign .positive (p.g) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.g : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns4_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.negative,.negative,.negative]

private theorem numeratorCorrect4_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns4_4 j) ((certificate4_4 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (((-1 * p.f) + (-1 * p.g * p.l)))
    suffices hh : HasSign .negative (((-1 * p.f) + (-1 * p.g * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.f) + (-1 * p.g * p.l)) : ℝ) < 0
    have hp : 0 < ((p.f + (p.g * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .negative ((-1 * p.g * p.k))
    suffices hh : HasSign .negative ((-1 * p.g * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.g * p.k) : ℝ) < 0
    have hp : 0 < ((p.g * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate4_5 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 4) 5 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,p.c,0,0,0]
  numerator := ![p.a,(-1 * p.b),0,(-1 * p.c * p.l),0,(-1 + (-1 * p.c * p.k))]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns4_5 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.zero,.zero,.positive]

private theorem rateCorrect4_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns4_5 j) ((certificate4_5 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.c))
    suffices hh : HasSign .positive (p.c) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.c : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity

private def numeratorSigns4_5 : Fin 6 → CoefficientSign := ![.positive,.negative,.zero,.negative,.zero,.negative]

private theorem numeratorCorrect4_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns4_5 j) ((certificate4_5 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive (p.a)
    suffices hh : HasSign .positive (p.a) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.a : ℝ)
    positivity
  · change HasSign .negative ((-1 * p.b))
    suffices hh : HasSign .negative ((-1 * p.b)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.b) : ℝ) < 0
    have hp : 0 < (p.b : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.c * p.l))
    suffices hh : HasSign .negative ((-1 * p.c * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.c * p.l) : ℝ) < 0
    have hp : 0 < ((p.c * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.c * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.c * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.c * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate5_1 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 5) 1 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,-1,0,0,0,p.j]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns5_1 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.zero,.zero,.zero]

private theorem rateCorrect5_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns5_1 j) ((certificate5_1 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns5_1 : Fin 6 → CoefficientSign := ![.zero,.negative,.zero,.zero,.zero,.positive]

private theorem numeratorCorrect5_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns5_1 j) ((certificate5_1 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.j)
    suffices hh : HasSign .positive (p.j) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.j : ℝ)
    positivity

private def certificate5_3 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 5) 3 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,p.i,0,-1,p.h,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns5_3 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.positive,.zero,.zero]

private theorem rateCorrect5_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns5_3 j) ((certificate5_3 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns5_3 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.negative,.positive,.zero]

private theorem numeratorCorrect5_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns5_3 j) ((certificate5_3 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.i)
    suffices hh : HasSign .positive (p.i) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.i : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .positive (p.h)
    suffices hh : HasSign .positive (p.h) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.h : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate5_4 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 5) 4 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,p.g,0,0,0]
  numerator := ![0,0,0,((-1 * p.f) + (-1 * p.g * p.l)),-1,(-1 * p.g * p.k)]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns5_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.zero,.positive,.zero]

private theorem rateCorrect5_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns5_4 j) ((certificate5_4 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.g))
    suffices hh : HasSign .positive (p.g) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.g : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns5_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.negative,.negative,.negative]

private theorem numeratorCorrect5_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns5_4 j) ((certificate5_4 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (((-1 * p.f) + (-1 * p.g * p.l)))
    suffices hh : HasSign .negative (((-1 * p.f) + (-1 * p.g * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.f) + (-1 * p.g * p.l)) : ℝ) < 0
    have hp : 0 < ((p.f + (p.g * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .negative ((-1 * p.g * p.k))
    suffices hh : HasSign .negative ((-1 * p.g * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.g * p.k) : ℝ) < 0
    have hp : 0 < ((p.g * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate5_5 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 5) 5 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![p.a,0,p.c,0,0,0]
  numerator := ![0,(-1 * p.b),0,(-1 * p.c * p.l),(p.a * p.e),(-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k))]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ]
    ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns5_5 : Fin 6 → CoefficientSign := ![.positive,.zero,.positive,.zero,.zero,.positive]

private theorem rateCorrect5_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns5_5 j) ((certificate5_5 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((0 + p.a))
    suffices hh : HasSign .positive (p.a) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.a : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.c))
    suffices hh : HasSign .positive (p.c) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.c : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity

private def numeratorSigns5_5 : Fin 6 → CoefficientSign := ![.zero,.negative,.zero,.negative,.positive,.negative]

private theorem numeratorCorrect5_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns5_5 j) ((certificate5_5 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.b))
    suffices hh : HasSign .negative ((-1 * p.b)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.b) : ℝ) < 0
    have hp : 0 < (p.b : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.c * p.l))
    suffices hh : HasSign .negative ((-1 * p.c * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.c * p.l) : ℝ) < 0
    have hp : 0 < ((p.c * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((p.a * p.e))
    suffices hh : HasSign .positive ((p.a * p.e)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a * p.e) : ℝ)
    positivity
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.c * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate6_0 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 6) 0 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![-1,0,0,0,p.e,(-1 * p.d)]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns6_0 : Fin 6 → CoefficientSign := ![.positive,.zero,.zero,.zero,.zero,.zero]

private theorem rateCorrect6_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns6_0 j) ((certificate6_0 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns6_0 : Fin 6 → CoefficientSign := ![.negative,.zero,.zero,.zero,.positive,.negative]

private theorem numeratorCorrect6_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns6_0 j) ((certificate6_0 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.e)
    suffices hh : HasSign .positive (p.e) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.e : ℝ)
    positivity
  · change HasSign .negative ((-1 * p.d))
    suffices hh : HasSign .negative ((-1 * p.d)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.d) : ℝ) < 0
    have hp : 0 < (p.d : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate6_3 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 6) 3 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,p.i,0,0,0,0]
  numerator := ![0,0,0,-1,p.h,(p.i * p.j)]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns6_3 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.positive,.zero,.zero]

private theorem rateCorrect6_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns6_3 j) ((certificate6_3 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.i))
    suffices hh : HasSign .positive (p.i) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.i : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns6_3 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.negative,.positive,.positive]

private theorem numeratorCorrect6_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns6_3 j) ((certificate6_3 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .positive (p.h)
    suffices hh : HasSign .positive (p.h) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.h : ℝ)
    positivity
  · change HasSign .positive ((p.i * p.j))
    suffices hh : HasSign .positive ((p.i * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.i * p.j) : ℝ)
    positivity

private def certificate6_4 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 6) 4 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,p.g,0,0,0]
  numerator := ![0,0,0,((-1 * p.f) + (-1 * p.g * p.l)),-1,(-1 * p.g * p.k)]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns6_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.zero,.positive,.zero]

private theorem rateCorrect6_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns6_4 j) ((certificate6_4 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.g))
    suffices hh : HasSign .positive (p.g) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.g : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns6_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.negative,.negative,.negative]

private theorem numeratorCorrect6_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns6_4 j) ((certificate6_4 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (((-1 * p.f) + (-1 * p.g * p.l)))
    suffices hh : HasSign .negative (((-1 * p.f) + (-1 * p.g * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.f) + (-1 * p.g * p.l)) : ℝ) < 0
    have hp : 0 < ((p.f + (p.g * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .negative ((-1 * p.g * p.k))
    suffices hh : HasSign .negative ((-1 * p.g * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.g * p.k) : ℝ) < 0
    have hp : 0 < ((p.g * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate6_5 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 6) 5 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,(-1 * p.b),p.c,0,0,0]
  numerator := ![p.a,0,0,(-1 * p.c * p.l),0,(-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k))]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ]
    ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns6_5 : Fin 6 → CoefficientSign := ![.zero,.negative,.positive,.zero,.zero,.positive]

private theorem rateCorrect6_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns6_5 j) ((certificate6_5 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.b)))
    suffices hh : HasSign .negative ((-1 * p.b)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.b) : ℝ) < 0
    have hp : 0 < (p.b : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((0 + p.c))
    suffices hh : HasSign .positive (p.c) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.c : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity

private def numeratorSigns6_5 : Fin 6 → CoefficientSign := ![.positive,.zero,.zero,.negative,.zero,.negative]

private theorem numeratorCorrect6_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns6_5 j) ((certificate6_5 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive (p.a)
    suffices hh : HasSign .positive (p.a) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.a : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.c * p.l))
    suffices hh : HasSign .negative ((-1 * p.c * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.c * p.l) : ℝ) < 0
    have hp : 0 < ((p.c * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.b * p.j) + (p.c * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate7_3 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 7) 3 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,p.i,0,0,0,0]
  numerator := ![0,0,0,-1,p.h,(p.i * p.j)]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns7_3 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.positive,.zero,.zero]

private theorem rateCorrect7_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns7_3 j) ((certificate7_3 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.i))
    suffices hh : HasSign .positive (p.i) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.i : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns7_3 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.negative,.positive,.positive]

private theorem numeratorCorrect7_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns7_3 j) ((certificate7_3 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .positive (p.h)
    suffices hh : HasSign .positive (p.h) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.h : ℝ)
    positivity
  · change HasSign .positive ((p.i * p.j))
    suffices hh : HasSign .positive ((p.i * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.i * p.j) : ℝ)
    positivity

private def certificate7_4 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 7) 4 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,p.g,0,0,0]
  numerator := ![0,0,0,((-1 * p.f) + (-1 * p.g * p.l)),-1,(-1 * p.g * p.k)]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns7_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.zero,.positive,.zero]

private theorem rateCorrect7_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns7_4 j) ((certificate7_4 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.g))
    suffices hh : HasSign .positive (p.g) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.g : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns7_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.negative,.negative,.negative]

private theorem numeratorCorrect7_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns7_4 j) ((certificate7_4 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (((-1 * p.f) + (-1 * p.g * p.l)))
    suffices hh : HasSign .negative (((-1 * p.f) + (-1 * p.g * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.f) + (-1 * p.g * p.l)) : ℝ) < 0
    have hp : 0 < ((p.f + (p.g * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .negative ((-1 * p.g * p.k))
    suffices hh : HasSign .negative ((-1 * p.g * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.g * p.k) : ℝ) < 0
    have hp : 0 < ((p.g * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate7_5 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 7) 5 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![p.a,(-1 * p.b),p.c,0,0,0]
  numerator := ![0,0,0,(-1 * p.c * p.l),(p.a * p.e),(-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k))]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ]
    ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns7_5 : Fin 6 → CoefficientSign := ![.positive,.negative,.positive,.zero,.zero,.positive]

private theorem rateCorrect7_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns7_5 j) ((certificate7_5 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((0 + p.a))
    suffices hh : HasSign .positive (p.a) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.a : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.b)))
    suffices hh : HasSign .negative ((-1 * p.b)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.b) : ℝ) < 0
    have hp : 0 < (p.b : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((0 + p.c))
    suffices hh : HasSign .positive (p.c) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.c : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity

private def numeratorSigns7_5 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.negative,.positive,.negative]

private theorem numeratorCorrect7_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns7_5 j) ((certificate7_5 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.c * p.l))
    suffices hh : HasSign .negative ((-1 * p.c * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.c * p.l) : ℝ) < 0
    have hp : 0 < ((p.c * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((p.a * p.e))
    suffices hh : HasSign .positive ((p.a * p.e)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a * p.e) : ℝ)
    positivity
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate8_0 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 8) 0 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![-1,0,0,0,p.e,(-1 * p.d)]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns8_0 : Fin 6 → CoefficientSign := ![.positive,.zero,.zero,.zero,.zero,.zero]

private theorem rateCorrect8_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns8_0 j) ((certificate8_0 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns8_0 : Fin 6 → CoefficientSign := ![.negative,.zero,.zero,.zero,.positive,.negative]

private theorem numeratorCorrect8_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns8_0 j) ((certificate8_0 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.e)
    suffices hh : HasSign .positive (p.e) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.e : ℝ)
    positivity
  · change HasSign .negative ((-1 * p.d))
    suffices hh : HasSign .negative ((-1 * p.d)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.d) : ℝ) < 0
    have hp : 0 < (p.d : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate8_1 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 8) 1 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,-1,0,0,0,p.j]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns8_1 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.zero,.zero,.zero]

private theorem rateCorrect8_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns8_1 j) ((certificate8_1 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns8_1 : Fin 6 → CoefficientSign := ![.zero,.negative,.zero,.zero,.zero,.positive]

private theorem numeratorCorrect8_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns8_1 j) ((certificate8_1 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.j)
    suffices hh : HasSign .positive (p.j) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.j : ℝ)
    positivity

private def certificate8_2 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 8) 2 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,(-1 * p.l),0,0]
  numerator := ![0,(-1 * p.i * p.l),-1,0,(-1 * p.h * p.l),(-1 * p.k)]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns8_2 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.negative,.zero,.zero]

private theorem rateCorrect8_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns8_2 j) ((certificate8_2 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.l)))
    suffices hh : HasSign .negative ((-1 * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.l) : ℝ) < 0
    have hp : 0 < (p.l : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns8_2 : Fin 6 → CoefficientSign := ![.zero,.negative,.negative,.zero,.negative,.negative]

private theorem numeratorCorrect8_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns8_2 j) ((certificate8_2 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.i * p.l))
    suffices hh : HasSign .negative ((-1 * p.i * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.i * p.l) : ℝ) < 0
    have hp : 0 < ((p.i * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.h * p.l))
    suffices hh : HasSign .negative ((-1 * p.h * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.h * p.l) : ℝ) < 0
    have hp : 0 < ((p.h * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((-1 * p.k))
    suffices hh : HasSign .negative ((-1 * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.k) : ℝ) < 0
    have hp : 0 < (p.k : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate8_4 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 8) 4 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,(-1 * p.f),0,0]
  numerator := ![0,(-1 * p.f * p.i),p.g,0,(-1 + (-1 * p.f * p.h)),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns8_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.negative,.positive,.zero]

private theorem rateCorrect8_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns8_4 j) ((certificate8_4 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.f)))
    suffices hh : HasSign .negative ((-1 * p.f)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.f) : ℝ) < 0
    have hp : 0 < (p.f : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns8_4 : Fin 6 → CoefficientSign := ![.zero,.negative,.positive,.zero,.negative,.zero]

private theorem numeratorCorrect8_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns8_4 j) ((certificate8_4 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.f * p.i))
    suffices hh : HasSign .negative ((-1 * p.f * p.i)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.f * p.i) : ℝ) < 0
    have hp : 0 < ((p.f * p.i) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive (p.g)
    suffices hh : HasSign .positive (p.g) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.g : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.f * p.h)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.f * p.h)) : ℝ) < 0
    have hp : 0 < ((1 + (p.f * p.h)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate8_5 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 8) 5 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![p.a,(-1 * p.b),p.c,0,0,-1]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns8_5 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.zero,.zero,.positive]

private theorem rateCorrect8_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns8_5 j) ((certificate8_5 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity

private def numeratorSigns8_5 : Fin 6 → CoefficientSign := ![.positive,.negative,.positive,.zero,.zero,.negative]

private theorem numeratorCorrect8_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns8_5 j) ((certificate8_5 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive (p.a)
    suffices hh : HasSign .positive (p.a) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.a : ℝ)
    positivity
  · change HasSign .negative ((-1 * p.b))
    suffices hh : HasSign .negative ((-1 * p.b)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.b) : ℝ) < 0
    have hp : 0 < (p.b : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive (p.c)
    suffices hh : HasSign .positive (p.c) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.c : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring

private def certificate9_1 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 9) 1 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,-1,0,0,0,p.j]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns9_1 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.zero,.zero,.zero]

private theorem rateCorrect9_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns9_1 j) ((certificate9_1 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns9_1 : Fin 6 → CoefficientSign := ![.zero,.negative,.zero,.zero,.zero,.positive]

private theorem numeratorCorrect9_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns9_1 j) ((certificate9_1 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.j)
    suffices hh : HasSign .positive (p.j) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.j : ℝ)
    positivity

private def certificate9_2 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 9) 2 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,(-1 * p.l),0,0]
  numerator := ![0,(-1 * p.i * p.l),-1,0,(-1 * p.h * p.l),(-1 * p.k)]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns9_2 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.negative,.zero,.zero]

private theorem rateCorrect9_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns9_2 j) ((certificate9_2 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.l)))
    suffices hh : HasSign .negative ((-1 * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.l) : ℝ) < 0
    have hp : 0 < (p.l : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns9_2 : Fin 6 → CoefficientSign := ![.zero,.negative,.negative,.zero,.negative,.negative]

private theorem numeratorCorrect9_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns9_2 j) ((certificate9_2 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.i * p.l))
    suffices hh : HasSign .negative ((-1 * p.i * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.i * p.l) : ℝ) < 0
    have hp : 0 < ((p.i * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.h * p.l))
    suffices hh : HasSign .negative ((-1 * p.h * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.h * p.l) : ℝ) < 0
    have hp : 0 < ((p.h * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((-1 * p.k))
    suffices hh : HasSign .negative ((-1 * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.k) : ℝ) < 0
    have hp : 0 < (p.k : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate9_4 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 9) 4 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,(-1 * p.f),0,0]
  numerator := ![0,(-1 * p.f * p.i),p.g,0,(-1 + (-1 * p.f * p.h)),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns9_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.negative,.positive,.zero]

private theorem rateCorrect9_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns9_4 j) ((certificate9_4 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.f)))
    suffices hh : HasSign .negative ((-1 * p.f)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.f) : ℝ) < 0
    have hp : 0 < (p.f : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns9_4 : Fin 6 → CoefficientSign := ![.zero,.negative,.positive,.zero,.negative,.zero]

private theorem numeratorCorrect9_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns9_4 j) ((certificate9_4 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.f * p.i))
    suffices hh : HasSign .negative ((-1 * p.f * p.i)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.f * p.i) : ℝ) < 0
    have hp : 0 < ((p.f * p.i) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive (p.g)
    suffices hh : HasSign .positive (p.g) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.g : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.f * p.h)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.f * p.h)) : ℝ) < 0
    have hp : 0 < ((1 + (p.f * p.h)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate9_5 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 9) 5 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![p.a,0,0,0,0,0]
  numerator := ![0,(-1 * p.b),p.c,0,(p.a * p.e),(-1 + (-1 * p.a * p.d))]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns9_5 : Fin 6 → CoefficientSign := ![.positive,.zero,.zero,.zero,.zero,.positive]

private theorem rateCorrect9_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns9_5 j) ((certificate9_5 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((0 + p.a))
    suffices hh : HasSign .positive (p.a) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.a : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity

private def numeratorSigns9_5 : Fin 6 → CoefficientSign := ![.zero,.negative,.positive,.zero,.positive,.negative]

private theorem numeratorCorrect9_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns9_5 j) ((certificate9_5 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.b))
    suffices hh : HasSign .negative ((-1 * p.b)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.b) : ℝ) < 0
    have hp : 0 < (p.b : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive (p.c)
    suffices hh : HasSign .positive (p.c) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.c : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.a * p.e))
    suffices hh : HasSign .positive ((p.a * p.e)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a * p.e) : ℝ)
    positivity
  · change HasSign .negative ((-1 + (-1 * p.a * p.d)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate10_0 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 10) 0 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![-1,0,0,0,p.e,(-1 * p.d)]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns10_0 : Fin 6 → CoefficientSign := ![.positive,.zero,.zero,.zero,.zero,.zero]

private theorem rateCorrect10_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns10_0 j) ((certificate10_0 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns10_0 : Fin 6 → CoefficientSign := ![.negative,.zero,.zero,.zero,.positive,.negative]

private theorem numeratorCorrect10_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns10_0 j) ((certificate10_0 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.e)
    suffices hh : HasSign .positive (p.e) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.e : ℝ)
    positivity
  · change HasSign .negative ((-1 * p.d))
    suffices hh : HasSign .negative ((-1 * p.d)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.d) : ℝ) < 0
    have hp : 0 < (p.d : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate10_2 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 10) 2 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,(-1 * p.i * p.l),0,(-1 * p.l),0,0]
  numerator := ![0,0,-1,0,(-1 * p.h * p.l),((-1 * p.k) + (-1 * p.i * p.j * p.l))]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns10_2 : Fin 6 → CoefficientSign := ![.zero,.negative,.positive,.negative,.zero,.zero]

private theorem rateCorrect10_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns10_2 j) ((certificate10_2 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.i * p.l)))
    suffices hh : HasSign .negative ((-1 * p.i * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.i * p.l) : ℝ) < 0
    have hp : 0 < ((p.i * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.l)))
    suffices hh : HasSign .negative ((-1 * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.l) : ℝ) < 0
    have hp : 0 < (p.l : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns10_2 : Fin 6 → CoefficientSign := ![.zero,.zero,.negative,.zero,.negative,.negative]

private theorem numeratorCorrect10_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns10_2 j) ((certificate10_2 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.h * p.l))
    suffices hh : HasSign .negative ((-1 * p.h * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.h * p.l) : ℝ) < 0
    have hp : 0 < ((p.h * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative (((-1 * p.k) + (-1 * p.i * p.j * p.l)))
    suffices hh : HasSign .negative (((-1 * p.k) + (-1 * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.k) + (-1 * p.i * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((p.k + (p.i * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate10_4 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 10) 4 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,(-1 * p.f * p.i),0,(-1 * p.f),0,0]
  numerator := ![0,0,p.g,0,(-1 + (-1 * p.f * p.h)),(-1 * p.f * p.i * p.j)]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns10_4 : Fin 6 → CoefficientSign := ![.zero,.negative,.zero,.negative,.positive,.zero]

private theorem rateCorrect10_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns10_4 j) ((certificate10_4 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.f * p.i)))
    suffices hh : HasSign .negative ((-1 * p.f * p.i)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.f * p.i) : ℝ) < 0
    have hp : 0 < ((p.f * p.i) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.f)))
    suffices hh : HasSign .negative ((-1 * p.f)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.f) : ℝ) < 0
    have hp : 0 < (p.f : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns10_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.zero,.negative,.negative]

private theorem numeratorCorrect10_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns10_4 j) ((certificate10_4 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.g)
    suffices hh : HasSign .positive (p.g) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.g : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.f * p.h)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.f * p.h)) : ℝ) < 0
    have hp : 0 < ((1 + (p.f * p.h)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((-1 * p.f * p.i * p.j))
    suffices hh : HasSign .negative ((-1 * p.f * p.i * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.f * p.i * p.j) : ℝ) < 0
    have hp : 0 < ((p.f * p.i * p.j) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate10_5 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 10) 5 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,(-1 * p.b),0,0,0,0]
  numerator := ![p.a,0,p.c,0,0,(-1 + (-1 * p.b * p.j))]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns10_5 : Fin 6 → CoefficientSign := ![.zero,.negative,.zero,.zero,.zero,.positive]

private theorem rateCorrect10_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns10_5 j) ((certificate10_5 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.b)))
    suffices hh : HasSign .negative ((-1 * p.b)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.b) : ℝ) < 0
    have hp : 0 < (p.b : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity

private def numeratorSigns10_5 : Fin 6 → CoefficientSign := ![.positive,.zero,.positive,.zero,.zero,.negative]

private theorem numeratorCorrect10_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns10_5 j) ((certificate10_5 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive (p.a)
    suffices hh : HasSign .positive (p.a) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.a : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.c)
    suffices hh : HasSign .positive (p.c) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.c : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.b * p.j)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.b * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.b * p.j)) : ℝ) < 0
    have hp : 0 < ((1 + (p.b * p.j)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate11_2 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 11) 2 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,(-1 * p.i * p.l),0,(-1 * p.l),0,0]
  numerator := ![0,0,-1,0,(-1 * p.h * p.l),((-1 * p.k) + (-1 * p.i * p.j * p.l))]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns11_2 : Fin 6 → CoefficientSign := ![.zero,.negative,.positive,.negative,.zero,.zero]

private theorem rateCorrect11_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns11_2 j) ((certificate11_2 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.i * p.l)))
    suffices hh : HasSign .negative ((-1 * p.i * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.i * p.l) : ℝ) < 0
    have hp : 0 < ((p.i * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.l)))
    suffices hh : HasSign .negative ((-1 * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.l) : ℝ) < 0
    have hp : 0 < (p.l : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns11_2 : Fin 6 → CoefficientSign := ![.zero,.zero,.negative,.zero,.negative,.negative]

private theorem numeratorCorrect11_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns11_2 j) ((certificate11_2 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.h * p.l))
    suffices hh : HasSign .negative ((-1 * p.h * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.h * p.l) : ℝ) < 0
    have hp : 0 < ((p.h * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative (((-1 * p.k) + (-1 * p.i * p.j * p.l)))
    suffices hh : HasSign .negative (((-1 * p.k) + (-1 * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.k) + (-1 * p.i * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((p.k + (p.i * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate11_4 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 11) 4 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,(-1 * p.f * p.i),0,(-1 * p.f),0,0]
  numerator := ![0,0,p.g,0,(-1 + (-1 * p.f * p.h)),(-1 * p.f * p.i * p.j)]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns11_4 : Fin 6 → CoefficientSign := ![.zero,.negative,.zero,.negative,.positive,.zero]

private theorem rateCorrect11_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns11_4 j) ((certificate11_4 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.f * p.i)))
    suffices hh : HasSign .negative ((-1 * p.f * p.i)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.f * p.i) : ℝ) < 0
    have hp : 0 < ((p.f * p.i) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.f)))
    suffices hh : HasSign .negative ((-1 * p.f)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.f) : ℝ) < 0
    have hp : 0 < (p.f : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns11_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.zero,.negative,.negative]

private theorem numeratorCorrect11_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns11_4 j) ((certificate11_4 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.g)
    suffices hh : HasSign .positive (p.g) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.g : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.f * p.h)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.f * p.h)) : ℝ) < 0
    have hp : 0 < ((1 + (p.f * p.h)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((-1 * p.f * p.i * p.j))
    suffices hh : HasSign .negative ((-1 * p.f * p.i * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.f * p.i * p.j) : ℝ) < 0
    have hp : 0 < ((p.f * p.i * p.j) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate11_5 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 11) 5 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![p.a,(-1 * p.b),0,0,0,0]
  numerator := ![0,0,p.c,0,(p.a * p.e),(-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j))]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ]
    ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns11_5 : Fin 6 → CoefficientSign := ![.positive,.negative,.zero,.zero,.zero,.positive]

private theorem rateCorrect11_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns11_5 j) ((certificate11_5 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((0 + p.a))
    suffices hh : HasSign .positive (p.a) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.a : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.b)))
    suffices hh : HasSign .negative ((-1 * p.b)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.b) : ℝ) < 0
    have hp : 0 < (p.b : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity

private def numeratorSigns11_5 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.zero,.positive,.negative]

private theorem numeratorCorrect11_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns11_5 j) ((certificate11_5 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.c)
    suffices hh : HasSign .positive (p.c) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.c : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.a * p.e))
    suffices hh : HasSign .positive ((p.a * p.e)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a * p.e) : ℝ)
    positivity
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.b * p.j)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate12_0 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 12) 0 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![-1,0,0,0,p.e,(-1 * p.d)]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns12_0 : Fin 6 → CoefficientSign := ![.positive,.zero,.zero,.zero,.zero,.zero]

private theorem rateCorrect12_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns12_0 j) ((certificate12_0 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns12_0 : Fin 6 → CoefficientSign := ![.negative,.zero,.zero,.zero,.positive,.negative]

private theorem numeratorCorrect12_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns12_0 j) ((certificate12_0 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.e)
    suffices hh : HasSign .positive (p.e) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.e : ℝ)
    positivity
  · change HasSign .negative ((-1 * p.d))
    suffices hh : HasSign .negative ((-1 * p.d)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.d) : ℝ) < 0
    have hp : 0 < (p.d : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate12_1 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 12) 1 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,-1,0,0,0,p.j]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns12_1 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.zero,.zero,.zero]

private theorem rateCorrect12_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns12_1 j) ((certificate12_1 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns12_1 : Fin 6 → CoefficientSign := ![.zero,.negative,.zero,.zero,.zero,.positive]

private theorem numeratorCorrect12_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns12_1 j) ((certificate12_1 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.j)
    suffices hh : HasSign .positive (p.j) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.j : ℝ)
    positivity

private def certificate12_4 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 12) 4 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,p.g,((-1 * p.f) + (-1 * p.g * p.l)),0,0]
  numerator := ![0,((-1 * p.f * p.i) + (-1 * p.g * p.i * p.l)),0,0,(-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)),(-1 * p.g * p.k)]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns12_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.negative,.positive,.zero]

private theorem rateCorrect12_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns12_4 j) ((certificate12_4 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.g))
    suffices hh : HasSign .positive (p.g) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.g : ℝ)
    positivity
  · change HasSign .negative ((0 + ((-1 * p.f) + (-1 * p.g * p.l))))
    suffices hh : HasSign .negative (((-1 * p.f) + (-1 * p.g * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.f) + (-1 * p.g * p.l)) : ℝ) < 0
    have hp : 0 < ((p.f + (p.g * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns12_4 : Fin 6 → CoefficientSign := ![.zero,.negative,.zero,.zero,.negative,.negative]

private theorem numeratorCorrect12_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns12_4 j) ((certificate12_4 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (((-1 * p.f * p.i) + (-1 * p.g * p.i * p.l)))
    suffices hh : HasSign .negative (((-1 * p.f * p.i) + (-1 * p.g * p.i * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.f * p.i) + (-1 * p.g * p.i * p.l)) : ℝ) < 0
    have hp : 0 < (((p.f * p.i) + (p.g * p.i * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.f * p.h) + (p.g * p.h * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((-1 * p.g * p.k))
    suffices hh : HasSign .negative ((-1 * p.g * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.g * p.k) : ℝ) < 0
    have hp : 0 < ((p.g * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate12_5 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 12) 5 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,p.c,(-1 * p.c * p.l),0,0]
  numerator := ![p.a,((-1 * p.b) + (-1 * p.c * p.i * p.l)),0,0,(-1 * p.c * p.h * p.l),(-1 + (-1 * p.c * p.k))]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns12_5 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.negative,.zero,.positive]

private theorem rateCorrect12_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns12_5 j) ((certificate12_5 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.c))
    suffices hh : HasSign .positive (p.c) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.c : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.c * p.l)))
    suffices hh : HasSign .negative ((-1 * p.c * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.c * p.l) : ℝ) < 0
    have hp : 0 < ((p.c * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity

private def numeratorSigns12_5 : Fin 6 → CoefficientSign := ![.positive,.negative,.zero,.zero,.negative,.negative]

private theorem numeratorCorrect12_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns12_5 j) ((certificate12_5 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive (p.a)
    suffices hh : HasSign .positive (p.a) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.a : ℝ)
    positivity
  · change HasSign .negative (((-1 * p.b) + (-1 * p.c * p.i * p.l)))
    suffices hh : HasSign .negative (((-1 * p.b) + (-1 * p.c * p.i * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.b) + (-1 * p.c * p.i * p.l)) : ℝ) < 0
    have hp : 0 < ((p.b + (p.c * p.i * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.c * p.h * p.l))
    suffices hh : HasSign .negative ((-1 * p.c * p.h * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.c * p.h * p.l) : ℝ) < 0
    have hp : 0 < ((p.c * p.h * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((-1 + (-1 * p.c * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.c * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.c * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate13_1 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 13) 1 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,-1,0,0,0,p.j]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns13_1 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.zero,.zero,.zero]

private theorem rateCorrect13_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns13_1 j) ((certificate13_1 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns13_1 : Fin 6 → CoefficientSign := ![.zero,.negative,.zero,.zero,.zero,.positive]

private theorem numeratorCorrect13_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns13_1 j) ((certificate13_1 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.j)
    suffices hh : HasSign .positive (p.j) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.j : ℝ)
    positivity

private def certificate13_4 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 13) 4 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,p.g,((-1 * p.f) + (-1 * p.g * p.l)),0,0]
  numerator := ![0,((-1 * p.f * p.i) + (-1 * p.g * p.i * p.l)),0,0,(-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)),(-1 * p.g * p.k)]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns13_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.negative,.positive,.zero]

private theorem rateCorrect13_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns13_4 j) ((certificate13_4 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.g))
    suffices hh : HasSign .positive (p.g) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.g : ℝ)
    positivity
  · change HasSign .negative ((0 + ((-1 * p.f) + (-1 * p.g * p.l))))
    suffices hh : HasSign .negative (((-1 * p.f) + (-1 * p.g * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.f) + (-1 * p.g * p.l)) : ℝ) < 0
    have hp : 0 < ((p.f + (p.g * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns13_4 : Fin 6 → CoefficientSign := ![.zero,.negative,.zero,.zero,.negative,.negative]

private theorem numeratorCorrect13_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns13_4 j) ((certificate13_4 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (((-1 * p.f * p.i) + (-1 * p.g * p.i * p.l)))
    suffices hh : HasSign .negative (((-1 * p.f * p.i) + (-1 * p.g * p.i * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.f * p.i) + (-1 * p.g * p.i * p.l)) : ℝ) < 0
    have hp : 0 < (((p.f * p.i) + (p.g * p.i * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.f * p.h) + (p.g * p.h * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((-1 * p.g * p.k))
    suffices hh : HasSign .negative ((-1 * p.g * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.g * p.k) : ℝ) < 0
    have hp : 0 < ((p.g * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate13_5 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 13) 5 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![p.a,0,p.c,(-1 * p.c * p.l),0,0]
  numerator := ![0,((-1 * p.b) + (-1 * p.c * p.i * p.l)),0,0,((p.a * p.e) + (-1 * p.c * p.h * p.l)),(-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k))]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns13_5 : Fin 6 → CoefficientSign := ![.positive,.zero,.positive,.negative,.zero,.positive]

private theorem rateCorrect13_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns13_5 j) ((certificate13_5 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((0 + p.a))
    suffices hh : HasSign .positive (p.a) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.a : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.c))
    suffices hh : HasSign .positive (p.c) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.c : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.c * p.l)))
    suffices hh : HasSign .negative ((-1 * p.c * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.c * p.l) : ℝ) < 0
    have hp : 0 < ((p.c * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity

private def numeratorSigns13_5 : Fin 6 → CoefficientSign := ![.zero,.negative,.zero,.zero,.unknown,.negative]

private theorem numeratorCorrect13_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns13_5 j) ((certificate13_5 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (((-1 * p.b) + (-1 * p.c * p.i * p.l)))
    suffices hh : HasSign .negative (((-1 * p.b) + (-1 * p.c * p.i * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.b) + (-1 * p.c * p.i * p.l)) : ℝ) < 0
    have hp : 0 < ((p.b + (p.c * p.i * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .unknown (((p.a * p.e) + (-1 * p.c * p.h * p.l)))
    suffices hh : HasSign .unknown (((p.a * p.e) + (-1 * p.c * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.c * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate14_0 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 14) 0 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![-1,0,0,0,p.e,(-1 * p.d)]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns14_0 : Fin 6 → CoefficientSign := ![.positive,.zero,.zero,.zero,.zero,.zero]

private theorem rateCorrect14_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns14_0 j) ((certificate14_0 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns14_0 : Fin 6 → CoefficientSign := ![.negative,.zero,.zero,.zero,.positive,.negative]

private theorem numeratorCorrect14_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns14_0 j) ((certificate14_0 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.e)
    suffices hh : HasSign .positive (p.e) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.e : ℝ)
    positivity
  · change HasSign .negative ((-1 * p.d))
    suffices hh : HasSign .negative ((-1 * p.d)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.d) : ℝ) < 0
    have hp : 0 < (p.d : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate14_4 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 14) 4 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,((-1 * p.f * p.i) + (-1 * p.g * p.i * p.l)),p.g,((-1 * p.f) + (-1 * p.g * p.l)),0,0]
  numerator := ![0,0,0,0,(-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)),((-1 * p.g * p.k) + (-1 * p.f * p.i * p.j) + (-1 * p.g * p.i * p.j * p.l))]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns14_4 : Fin 6 → CoefficientSign := ![.zero,.negative,.positive,.negative,.positive,.zero]

private theorem rateCorrect14_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns14_4 j) ((certificate14_4 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + ((-1 * p.f * p.i) + (-1 * p.g * p.i * p.l))))
    suffices hh : HasSign .negative (((-1 * p.f * p.i) + (-1 * p.g * p.i * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.f * p.i) + (-1 * p.g * p.i * p.l)) : ℝ) < 0
    have hp : 0 < (((p.f * p.i) + (p.g * p.i * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((0 + p.g))
    suffices hh : HasSign .positive (p.g) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.g : ℝ)
    positivity
  · change HasSign .negative ((0 + ((-1 * p.f) + (-1 * p.g * p.l))))
    suffices hh : HasSign .negative (((-1 * p.f) + (-1 * p.g * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.f) + (-1 * p.g * p.l)) : ℝ) < 0
    have hp : 0 < ((p.f + (p.g * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns14_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.zero,.negative,.negative]

private theorem numeratorCorrect14_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns14_4 j) ((certificate14_4 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.f * p.h) + (p.g * p.h * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative (((-1 * p.g * p.k) + (-1 * p.f * p.i * p.j) + (-1 * p.g * p.i * p.j * p.l)))
    suffices hh : HasSign .negative (((-1 * p.g * p.k) + (-1 * p.f * p.i * p.j) + (-1 * p.g * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.g * p.k) + (-1 * p.f * p.i * p.j) + (-1 * p.g * p.i * p.j * p.l)) : ℝ) < 0
    have hp : 0 < (((p.g * p.k) + (p.f * p.i * p.j) + (p.g * p.i * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate14_5 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 14) 5 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,((-1 * p.b) + (-1 * p.c * p.i * p.l)),p.c,(-1 * p.c * p.l),0,0]
  numerator := ![p.a,0,0,0,(-1 * p.c * p.h * p.l),(-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.c * p.i * p.j * p.l))]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns14_5 : Fin 6 → CoefficientSign := ![.zero,.negative,.positive,.negative,.zero,.positive]

private theorem rateCorrect14_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns14_5 j) ((certificate14_5 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + ((-1 * p.b) + (-1 * p.c * p.i * p.l))))
    suffices hh : HasSign .negative (((-1 * p.b) + (-1 * p.c * p.i * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.b) + (-1 * p.c * p.i * p.l)) : ℝ) < 0
    have hp : 0 < ((p.b + (p.c * p.i * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((0 + p.c))
    suffices hh : HasSign .positive (p.c) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.c : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.c * p.l)))
    suffices hh : HasSign .negative ((-1 * p.c * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.c * p.l) : ℝ) < 0
    have hp : 0 < ((p.c * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity

private def numeratorSigns14_5 : Fin 6 → CoefficientSign := ![.positive,.zero,.zero,.zero,.negative,.negative]

private theorem numeratorCorrect14_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns14_5 j) ((certificate14_5 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive (p.a)
    suffices hh : HasSign .positive (p.a) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.a : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.c * p.h * p.l))
    suffices hh : HasSign .negative ((-1 * p.c * p.h * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.c * p.h * p.l) : ℝ) < 0
    have hp : 0 < ((p.c * p.h * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.c * p.i * p.j * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.c * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.c * p.i * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.b * p.j) + (p.c * p.k) + (p.c * p.i * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate15_4 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 15) 4 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,((-1 * p.f * p.i) + (-1 * p.g * p.i * p.l)),p.g,((-1 * p.f) + (-1 * p.g * p.l)),0,0]
  numerator := ![0,0,0,0,(-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)),((-1 * p.g * p.k) + (-1 * p.f * p.i * p.j) + (-1 * p.g * p.i * p.j * p.l))]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns15_4 : Fin 6 → CoefficientSign := ![.zero,.negative,.positive,.negative,.positive,.zero]

private theorem rateCorrect15_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns15_4 j) ((certificate15_4 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + ((-1 * p.f * p.i) + (-1 * p.g * p.i * p.l))))
    suffices hh : HasSign .negative (((-1 * p.f * p.i) + (-1 * p.g * p.i * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.f * p.i) + (-1 * p.g * p.i * p.l)) : ℝ) < 0
    have hp : 0 < (((p.f * p.i) + (p.g * p.i * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((0 + p.g))
    suffices hh : HasSign .positive (p.g) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.g : ℝ)
    positivity
  · change HasSign .negative ((0 + ((-1 * p.f) + (-1 * p.g * p.l))))
    suffices hh : HasSign .negative (((-1 * p.f) + (-1 * p.g * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.f) + (-1 * p.g * p.l)) : ℝ) < 0
    have hp : 0 < ((p.f + (p.g * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns15_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.zero,.negative,.negative]

private theorem numeratorCorrect15_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns15_4 j) ((certificate15_4 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.f * p.h) + (p.g * p.h * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative (((-1 * p.g * p.k) + (-1 * p.f * p.i * p.j) + (-1 * p.g * p.i * p.j * p.l)))
    suffices hh : HasSign .negative (((-1 * p.g * p.k) + (-1 * p.f * p.i * p.j) + (-1 * p.g * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.g * p.k) + (-1 * p.f * p.i * p.j) + (-1 * p.g * p.i * p.j * p.l)) : ℝ) < 0
    have hp : 0 < (((p.g * p.k) + (p.f * p.i * p.j) + (p.g * p.i * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate15_5 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 15) 5 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![p.a,((-1 * p.b) + (-1 * p.c * p.i * p.l)),p.c,(-1 * p.c * p.l),0,0]
  numerator := ![0,0,0,0,((p.a * p.e) + (-1 * p.c * p.h * p.l)),(-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.c * p.i * p.j * p.l))]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns15_5 : Fin 6 → CoefficientSign := ![.positive,.negative,.positive,.negative,.zero,.positive]

private theorem rateCorrect15_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns15_5 j) ((certificate15_5 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((0 + p.a))
    suffices hh : HasSign .positive (p.a) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.a : ℝ)
    positivity
  · change HasSign .negative ((0 + ((-1 * p.b) + (-1 * p.c * p.i * p.l))))
    suffices hh : HasSign .negative (((-1 * p.b) + (-1 * p.c * p.i * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.b) + (-1 * p.c * p.i * p.l)) : ℝ) < 0
    have hp : 0 < ((p.b + (p.c * p.i * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((0 + p.c))
    suffices hh : HasSign .positive (p.c) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.c : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.c * p.l)))
    suffices hh : HasSign .negative ((-1 * p.c * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.c * p.l) : ℝ) < 0
    have hp : 0 < ((p.c * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity

private def numeratorSigns15_5 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.zero,.unknown,.negative]

private theorem numeratorCorrect15_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns15_5 j) ((certificate15_5 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .unknown (((p.a * p.e) + (-1 * p.c * p.h * p.l)))
    suffices hh : HasSign .unknown (((p.a * p.e) + (-1 * p.c * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.c * p.i * p.j * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.c * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.c * p.i * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k) + (p.c * p.i * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate16_0 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 16) 0 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,p.e,0]
  numerator := ![-1,0,(p.e * p.g),(-1 * p.e * p.f),0,(-1 * p.d)]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns16_0 : Fin 6 → CoefficientSign := ![.positive,.zero,.zero,.zero,.positive,.zero]

private theorem rateCorrect16_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns16_0 j) ((certificate16_0 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.e))
    suffices hh : HasSign .positive (p.e) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.e : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns16_0 : Fin 6 → CoefficientSign := ![.negative,.zero,.positive,.negative,.zero,.negative]

private theorem numeratorCorrect16_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns16_0 j) ((certificate16_0 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.e * p.g))
    suffices hh : HasSign .positive ((p.e * p.g)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.e * p.g) : ℝ)
    positivity
  · change HasSign .negative ((-1 * p.e * p.f))
    suffices hh : HasSign .negative ((-1 * p.e * p.f)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.e * p.f) : ℝ) < 0
    have hp : 0 < ((p.e * p.f) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.d))
    suffices hh : HasSign .negative ((-1 * p.d)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.d) : ℝ) < 0
    have hp : 0 < (p.d : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate16_1 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 16) 1 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,-1,0,0,0,p.j]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns16_1 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.zero,.zero,.zero]

private theorem rateCorrect16_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns16_1 j) ((certificate16_1 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns16_1 : Fin 6 → CoefficientSign := ![.zero,.negative,.zero,.zero,.zero,.positive]

private theorem numeratorCorrect16_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns16_1 j) ((certificate16_1 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.j)
    suffices hh : HasSign .positive (p.j) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.j : ℝ)
    positivity

private def certificate16_2 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 16) 2 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,0,-1,(-1 * p.l),0,(-1 * p.k)]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns16_2 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.zero,.zero,.zero]

private theorem rateCorrect16_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns16_2 j) ((certificate16_2 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns16_2 : Fin 6 → CoefficientSign := ![.zero,.zero,.negative,.negative,.zero,.negative]

private theorem numeratorCorrect16_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns16_2 j) ((certificate16_2 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .negative ((-1 * p.l))
    suffices hh : HasSign .negative ((-1 * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.l) : ℝ) < 0
    have hp : 0 < (p.l : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.k))
    suffices hh : HasSign .negative ((-1 * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.k) : ℝ) < 0
    have hp : 0 < (p.k : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate16_3 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 16) 3 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,p.h,0]
  numerator := ![0,p.i,(p.g * p.h),(-1 + (-1 * p.f * p.h)),0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns16_3 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.positive,.positive,.zero]

private theorem rateCorrect16_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns16_3 j) ((certificate16_3 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .positive ((0 + p.h))
    suffices hh : HasSign .positive (p.h) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.h : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns16_3 : Fin 6 → CoefficientSign := ![.zero,.positive,.positive,.negative,.zero,.zero]

private theorem numeratorCorrect16_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns16_3 j) ((certificate16_3 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.i)
    suffices hh : HasSign .positive (p.i) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.i : ℝ)
    positivity
  · change HasSign .positive ((p.g * p.h))
    suffices hh : HasSign .positive ((p.g * p.h)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.g * p.h) : ℝ)
    positivity
  · change HasSign .negative ((-1 + (-1 * p.f * p.h)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.f * p.h)) : ℝ) < 0
    have hp : 0 < ((1 + (p.f * p.h)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate16_5 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 16) 5 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![p.a,(-1 * p.b),p.c,0,0,-1]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns16_5 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.zero,.zero,.positive]

private theorem rateCorrect16_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns16_5 j) ((certificate16_5 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity

private def numeratorSigns16_5 : Fin 6 → CoefficientSign := ![.positive,.negative,.positive,.zero,.zero,.negative]

private theorem numeratorCorrect16_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns16_5 j) ((certificate16_5 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive (p.a)
    suffices hh : HasSign .positive (p.a) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.a : ℝ)
    positivity
  · change HasSign .negative ((-1 * p.b))
    suffices hh : HasSign .negative ((-1 * p.b)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.b) : ℝ) < 0
    have hp : 0 < (p.b : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive (p.c)
    suffices hh : HasSign .positive (p.c) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.c : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring

private def certificate17_1 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 17) 1 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,-1,0,0,0,p.j]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns17_1 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.zero,.zero,.zero]

private theorem rateCorrect17_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns17_1 j) ((certificate17_1 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns17_1 : Fin 6 → CoefficientSign := ![.zero,.negative,.zero,.zero,.zero,.positive]

private theorem numeratorCorrect17_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns17_1 j) ((certificate17_1 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.j)
    suffices hh : HasSign .positive (p.j) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.j : ℝ)
    positivity

private def certificate17_2 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 17) 2 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,0,-1,(-1 * p.l),0,(-1 * p.k)]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns17_2 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.zero,.zero,.zero]

private theorem rateCorrect17_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns17_2 j) ((certificate17_2 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns17_2 : Fin 6 → CoefficientSign := ![.zero,.zero,.negative,.negative,.zero,.negative]

private theorem numeratorCorrect17_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns17_2 j) ((certificate17_2 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .negative ((-1 * p.l))
    suffices hh : HasSign .negative ((-1 * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.l) : ℝ) < 0
    have hp : 0 < (p.l : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.k))
    suffices hh : HasSign .negative ((-1 * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.k) : ℝ) < 0
    have hp : 0 < (p.k : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate17_3 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 17) 3 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,p.h,0]
  numerator := ![0,p.i,(p.g * p.h),(-1 + (-1 * p.f * p.h)),0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns17_3 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.positive,.positive,.zero]

private theorem rateCorrect17_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns17_3 j) ((certificate17_3 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .positive ((0 + p.h))
    suffices hh : HasSign .positive (p.h) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.h : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns17_3 : Fin 6 → CoefficientSign := ![.zero,.positive,.positive,.negative,.zero,.zero]

private theorem numeratorCorrect17_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns17_3 j) ((certificate17_3 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.i)
    suffices hh : HasSign .positive (p.i) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.i : ℝ)
    positivity
  · change HasSign .positive ((p.g * p.h))
    suffices hh : HasSign .positive ((p.g * p.h)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.g * p.h) : ℝ)
    positivity
  · change HasSign .negative ((-1 + (-1 * p.f * p.h)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.f * p.h)) : ℝ) < 0
    have hp : 0 < ((1 + (p.f * p.h)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate17_5 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 17) 5 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![p.a,0,0,0,(p.a * p.e),0]
  numerator := ![0,(-1 * p.b),(p.c + (p.a * p.e * p.g)),(-1 * p.a * p.e * p.f),0,(-1 + (-1 * p.a * p.d))]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns17_5 : Fin 6 → CoefficientSign := ![.positive,.zero,.zero,.zero,.positive,.positive]

private theorem rateCorrect17_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns17_5 j) ((certificate17_5 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((0 + p.a))
    suffices hh : HasSign .positive (p.a) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.a : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + (p.a * p.e)))
    suffices hh : HasSign .positive ((p.a * p.e)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a * p.e) : ℝ)
    positivity
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity

private def numeratorSigns17_5 : Fin 6 → CoefficientSign := ![.zero,.negative,.positive,.negative,.zero,.negative]

private theorem numeratorCorrect17_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns17_5 j) ((certificate17_5 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.b))
    suffices hh : HasSign .negative ((-1 * p.b)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.b) : ℝ) < 0
    have hp : 0 < (p.b : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((p.c + (p.a * p.e * p.g)))
    suffices hh : HasSign .positive ((p.c + (p.a * p.e * p.g))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.c + (p.a * p.e * p.g)) : ℝ)
    positivity
  · change HasSign .negative ((-1 * p.a * p.e * p.f))
    suffices hh : HasSign .negative ((-1 * p.a * p.e * p.f)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.a * p.e * p.f) : ℝ) < 0
    have hp : 0 < ((p.a * p.e * p.f) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.a * p.d)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate18_0 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 18) 0 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,p.e,0]
  numerator := ![-1,0,(p.e * p.g),(-1 * p.e * p.f),0,(-1 * p.d)]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns18_0 : Fin 6 → CoefficientSign := ![.positive,.zero,.zero,.zero,.positive,.zero]

private theorem rateCorrect18_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns18_0 j) ((certificate18_0 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.e))
    suffices hh : HasSign .positive (p.e) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.e : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns18_0 : Fin 6 → CoefficientSign := ![.negative,.zero,.positive,.negative,.zero,.negative]

private theorem numeratorCorrect18_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns18_0 j) ((certificate18_0 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.e * p.g))
    suffices hh : HasSign .positive ((p.e * p.g)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.e * p.g) : ℝ)
    positivity
  · change HasSign .negative ((-1 * p.e * p.f))
    suffices hh : HasSign .negative ((-1 * p.e * p.f)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.e * p.f) : ℝ) < 0
    have hp : 0 < ((p.e * p.f) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.d))
    suffices hh : HasSign .negative ((-1 * p.d)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.d) : ℝ) < 0
    have hp : 0 < (p.d : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate18_2 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 18) 2 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,0,-1,(-1 * p.l),0,(-1 * p.k)]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns18_2 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.zero,.zero,.zero]

private theorem rateCorrect18_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns18_2 j) ((certificate18_2 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns18_2 : Fin 6 → CoefficientSign := ![.zero,.zero,.negative,.negative,.zero,.negative]

private theorem numeratorCorrect18_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns18_2 j) ((certificate18_2 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .negative ((-1 * p.l))
    suffices hh : HasSign .negative ((-1 * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.l) : ℝ) < 0
    have hp : 0 < (p.l : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.k))
    suffices hh : HasSign .negative ((-1 * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.k) : ℝ) < 0
    have hp : 0 < (p.k : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate18_3 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 18) 3 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,p.i,0,0,p.h,0]
  numerator := ![0,0,(p.g * p.h),(-1 + (-1 * p.f * p.h)),0,(p.i * p.j)]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns18_3 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.positive,.positive,.zero]

private theorem rateCorrect18_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns18_3 j) ((certificate18_3 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.i))
    suffices hh : HasSign .positive (p.i) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.i : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .positive ((0 + p.h))
    suffices hh : HasSign .positive (p.h) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.h : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns18_3 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.negative,.zero,.positive]

private theorem numeratorCorrect18_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns18_3 j) ((certificate18_3 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.g * p.h))
    suffices hh : HasSign .positive ((p.g * p.h)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.g * p.h) : ℝ)
    positivity
  · change HasSign .negative ((-1 + (-1 * p.f * p.h)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.f * p.h)) : ℝ) < 0
    have hp : 0 < ((1 + (p.f * p.h)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.i * p.j))
    suffices hh : HasSign .positive ((p.i * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.i * p.j) : ℝ)
    positivity

private def certificate18_5 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 18) 5 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,(-1 * p.b),0,0,0,0]
  numerator := ![p.a,0,p.c,0,0,(-1 + (-1 * p.b * p.j))]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns18_5 : Fin 6 → CoefficientSign := ![.zero,.negative,.zero,.zero,.zero,.positive]

private theorem rateCorrect18_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns18_5 j) ((certificate18_5 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.b)))
    suffices hh : HasSign .negative ((-1 * p.b)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.b) : ℝ) < 0
    have hp : 0 < (p.b : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity

private def numeratorSigns18_5 : Fin 6 → CoefficientSign := ![.positive,.zero,.positive,.zero,.zero,.negative]

private theorem numeratorCorrect18_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns18_5 j) ((certificate18_5 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive (p.a)
    suffices hh : HasSign .positive (p.a) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.a : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.c)
    suffices hh : HasSign .positive (p.c) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.c : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.b * p.j)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.b * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.b * p.j)) : ℝ) < 0
    have hp : 0 < ((1 + (p.b * p.j)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate19_2 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 19) 2 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,0,-1,(-1 * p.l),0,(-1 * p.k)]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns19_2 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.zero,.zero,.zero]

private theorem rateCorrect19_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns19_2 j) ((certificate19_2 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns19_2 : Fin 6 → CoefficientSign := ![.zero,.zero,.negative,.negative,.zero,.negative]

private theorem numeratorCorrect19_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns19_2 j) ((certificate19_2 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .negative ((-1 * p.l))
    suffices hh : HasSign .negative ((-1 * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.l) : ℝ) < 0
    have hp : 0 < (p.l : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.k))
    suffices hh : HasSign .negative ((-1 * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.k) : ℝ) < 0
    have hp : 0 < (p.k : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate19_3 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 19) 3 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,p.i,0,0,p.h,0]
  numerator := ![0,0,(p.g * p.h),(-1 + (-1 * p.f * p.h)),0,(p.i * p.j)]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns19_3 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.positive,.positive,.zero]

private theorem rateCorrect19_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns19_3 j) ((certificate19_3 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.i))
    suffices hh : HasSign .positive (p.i) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.i : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .positive ((0 + p.h))
    suffices hh : HasSign .positive (p.h) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.h : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns19_3 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.negative,.zero,.positive]

private theorem numeratorCorrect19_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns19_3 j) ((certificate19_3 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.g * p.h))
    suffices hh : HasSign .positive ((p.g * p.h)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.g * p.h) : ℝ)
    positivity
  · change HasSign .negative ((-1 + (-1 * p.f * p.h)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.f * p.h)) : ℝ) < 0
    have hp : 0 < ((1 + (p.f * p.h)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.i * p.j))
    suffices hh : HasSign .positive ((p.i * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.i * p.j) : ℝ)
    positivity

private def certificate19_5 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 19) 5 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![p.a,(-1 * p.b),0,0,(p.a * p.e),0]
  numerator := ![0,0,(p.c + (p.a * p.e * p.g)),(-1 * p.a * p.e * p.f),0,(-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j))]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ]
    ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns19_5 : Fin 6 → CoefficientSign := ![.positive,.negative,.zero,.zero,.positive,.positive]

private theorem rateCorrect19_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns19_5 j) ((certificate19_5 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((0 + p.a))
    suffices hh : HasSign .positive (p.a) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.a : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.b)))
    suffices hh : HasSign .negative ((-1 * p.b)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.b) : ℝ) < 0
    have hp : 0 < (p.b : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + (p.a * p.e)))
    suffices hh : HasSign .positive ((p.a * p.e)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a * p.e) : ℝ)
    positivity
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity

private def numeratorSigns19_5 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.negative,.zero,.negative]

private theorem numeratorCorrect19_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns19_5 j) ((certificate19_5 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.c + (p.a * p.e * p.g)))
    suffices hh : HasSign .positive ((p.c + (p.a * p.e * p.g))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.c + (p.a * p.e * p.g)) : ℝ)
    positivity
  · change HasSign .negative ((-1 * p.a * p.e * p.f))
    suffices hh : HasSign .negative ((-1 * p.a * p.e * p.f)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.a * p.e * p.f) : ℝ) < 0
    have hp : 0 < ((p.a * p.e * p.f) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.b * p.j)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate20_0 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 20) 0 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,(p.e * p.g),0,p.e,0]
  numerator := ![-1,0,0,((-1 * p.e * p.f) + (-1 * p.e * p.g * p.l)),0,((-1 * p.d) + (-1 * p.e * p.g * p.k))]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ]
    ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns20_0 : Fin 6 → CoefficientSign := ![.positive,.zero,.positive,.zero,.positive,.zero]

private theorem rateCorrect20_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns20_0 j) ((certificate20_0 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + (p.e * p.g)))
    suffices hh : HasSign .positive ((p.e * p.g)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.e * p.g) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.e))
    suffices hh : HasSign .positive (p.e) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.e : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns20_0 : Fin 6 → CoefficientSign := ![.negative,.zero,.zero,.negative,.zero,.negative]

private theorem numeratorCorrect20_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns20_0 j) ((certificate20_0 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (((-1 * p.e * p.f) + (-1 * p.e * p.g * p.l)))
    suffices hh : HasSign .negative (((-1 * p.e * p.f) + (-1 * p.e * p.g * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.e * p.f) + (-1 * p.e * p.g * p.l)) : ℝ) < 0
    have hp : 0 < (((p.e * p.f) + (p.e * p.g * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (((-1 * p.d) + (-1 * p.e * p.g * p.k)))
    suffices hh : HasSign .negative (((-1 * p.d) + (-1 * p.e * p.g * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.d) + (-1 * p.e * p.g * p.k)) : ℝ) < 0
    have hp : 0 < ((p.d + (p.e * p.g * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate20_1 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 20) 1 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,-1,0,0,0,p.j]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns20_1 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.zero,.zero,.zero]

private theorem rateCorrect20_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns20_1 j) ((certificate20_1 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns20_1 : Fin 6 → CoefficientSign := ![.zero,.negative,.zero,.zero,.zero,.positive]

private theorem numeratorCorrect20_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns20_1 j) ((certificate20_1 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.j)
    suffices hh : HasSign .positive (p.j) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.j : ℝ)
    positivity

private def certificate20_3 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 20) 3 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,(p.g * p.h),0,p.h,0]
  numerator := ![0,p.i,0,(-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)),0,(-1 * p.g * p.h * p.k)]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns20_3 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.positive,.positive,.zero]

private theorem rateCorrect20_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns20_3 j) ((certificate20_3 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + (p.g * p.h)))
    suffices hh : HasSign .positive ((p.g * p.h)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.g * p.h) : ℝ)
    positivity
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .positive ((0 + p.h))
    suffices hh : HasSign .positive (p.h) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.h : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns20_3 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.negative,.zero,.negative]

private theorem numeratorCorrect20_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns20_3 j) ((certificate20_3 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.i)
    suffices hh : HasSign .positive (p.i) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.i : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.f * p.h) + (p.g * p.h * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.g * p.h * p.k))
    suffices hh : HasSign .negative ((-1 * p.g * p.h * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.g * p.h * p.k) : ℝ) < 0
    have hp : 0 < ((p.g * p.h * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate20_5 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 20) 5 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,p.c,0,0,0]
  numerator := ![p.a,(-1 * p.b),0,(-1 * p.c * p.l),0,(-1 + (-1 * p.c * p.k))]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns20_5 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.zero,.zero,.positive]

private theorem rateCorrect20_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns20_5 j) ((certificate20_5 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.c))
    suffices hh : HasSign .positive (p.c) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.c : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity

private def numeratorSigns20_5 : Fin 6 → CoefficientSign := ![.positive,.negative,.zero,.negative,.zero,.negative]

private theorem numeratorCorrect20_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns20_5 j) ((certificate20_5 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive (p.a)
    suffices hh : HasSign .positive (p.a) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.a : ℝ)
    positivity
  · change HasSign .negative ((-1 * p.b))
    suffices hh : HasSign .negative ((-1 * p.b)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.b) : ℝ) < 0
    have hp : 0 < (p.b : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.c * p.l))
    suffices hh : HasSign .negative ((-1 * p.c * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.c * p.l) : ℝ) < 0
    have hp : 0 < ((p.c * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.c * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.c * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.c * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate21_1 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 21) 1 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,-1,0,0,0,p.j]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns21_1 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.zero,.zero,.zero]

private theorem rateCorrect21_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns21_1 j) ((certificate21_1 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns21_1 : Fin 6 → CoefficientSign := ![.zero,.negative,.zero,.zero,.zero,.positive]

private theorem numeratorCorrect21_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns21_1 j) ((certificate21_1 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.j)
    suffices hh : HasSign .positive (p.j) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.j : ℝ)
    positivity

private def certificate21_3 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 21) 3 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,(p.g * p.h),0,p.h,0]
  numerator := ![0,p.i,0,(-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)),0,(-1 * p.g * p.h * p.k)]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns21_3 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.positive,.positive,.zero]

private theorem rateCorrect21_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns21_3 j) ((certificate21_3 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + (p.g * p.h)))
    suffices hh : HasSign .positive ((p.g * p.h)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.g * p.h) : ℝ)
    positivity
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .positive ((0 + p.h))
    suffices hh : HasSign .positive (p.h) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.h : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns21_3 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.negative,.zero,.negative]

private theorem numeratorCorrect21_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns21_3 j) ((certificate21_3 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.i)
    suffices hh : HasSign .positive (p.i) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.i : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.f * p.h) + (p.g * p.h * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.g * p.h * p.k))
    suffices hh : HasSign .negative ((-1 * p.g * p.h * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.g * p.h * p.k) : ℝ) < 0
    have hp : 0 < ((p.g * p.h * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate21_5 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 21) 5 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![p.a,0,(p.c + (p.a * p.e * p.g)),0,(p.a * p.e),0]
  numerator := ![0,(-1 * p.b),0,((-1 * p.c * p.l) + (-1 * p.a * p.e * p.f) + (-1 * p.a * p.e * p.g * p.l)),0,(-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k) + (-1 * p.a * p.e * p.g * p.k))]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns21_5 : Fin 6 → CoefficientSign := ![.positive,.zero,.positive,.zero,.positive,.positive]

private theorem rateCorrect21_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns21_5 j) ((certificate21_5 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((0 + p.a))
    suffices hh : HasSign .positive (p.a) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.a : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + (p.c + (p.a * p.e * p.g))))
    suffices hh : HasSign .positive ((p.c + (p.a * p.e * p.g))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.c + (p.a * p.e * p.g)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + (p.a * p.e)))
    suffices hh : HasSign .positive ((p.a * p.e)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a * p.e) : ℝ)
    positivity
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity

private def numeratorSigns21_5 : Fin 6 → CoefficientSign := ![.zero,.negative,.zero,.negative,.zero,.negative]

private theorem numeratorCorrect21_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns21_5 j) ((certificate21_5 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.b))
    suffices hh : HasSign .negative ((-1 * p.b)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.b) : ℝ) < 0
    have hp : 0 < (p.b : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (((-1 * p.c * p.l) + (-1 * p.a * p.e * p.f) + (-1 * p.a * p.e * p.g * p.l)))
    suffices hh : HasSign .negative (((-1 * p.c * p.l) + (-1 * p.a * p.e * p.f) + (-1 * p.a * p.e * p.g * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.c * p.l) + (-1 * p.a * p.e * p.f) + (-1 * p.a * p.e * p.g * p.l)) : ℝ) < 0
    have hp : 0 < (((p.c * p.l) + (p.a * p.e * p.f) + (p.a * p.e * p.g * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k) + (-1 * p.a * p.e * p.g * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k) + (-1 * p.a * p.e * p.g * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k) + (-1 * p.a * p.e * p.g * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.c * p.k) + (p.a * p.e * p.g * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate22_0 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 22) 0 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,(p.e * p.g),0,p.e,0]
  numerator := ![-1,0,0,((-1 * p.e * p.f) + (-1 * p.e * p.g * p.l)),0,((-1 * p.d) + (-1 * p.e * p.g * p.k))]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ]
    ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns22_0 : Fin 6 → CoefficientSign := ![.positive,.zero,.positive,.zero,.positive,.zero]

private theorem rateCorrect22_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns22_0 j) ((certificate22_0 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + (p.e * p.g)))
    suffices hh : HasSign .positive ((p.e * p.g)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.e * p.g) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.e))
    suffices hh : HasSign .positive (p.e) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.e : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns22_0 : Fin 6 → CoefficientSign := ![.negative,.zero,.zero,.negative,.zero,.negative]

private theorem numeratorCorrect22_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns22_0 j) ((certificate22_0 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (((-1 * p.e * p.f) + (-1 * p.e * p.g * p.l)))
    suffices hh : HasSign .negative (((-1 * p.e * p.f) + (-1 * p.e * p.g * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.e * p.f) + (-1 * p.e * p.g * p.l)) : ℝ) < 0
    have hp : 0 < (((p.e * p.f) + (p.e * p.g * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (((-1 * p.d) + (-1 * p.e * p.g * p.k)))
    suffices hh : HasSign .negative (((-1 * p.d) + (-1 * p.e * p.g * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.d) + (-1 * p.e * p.g * p.k)) : ℝ) < 0
    have hp : 0 < ((p.d + (p.e * p.g * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate22_3 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 22) 3 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,p.i,(p.g * p.h),0,p.h,0]
  numerator := ![0,0,0,(-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)),0,((p.i * p.j) + (-1 * p.g * p.h * p.k))]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns22_3 : Fin 6 → CoefficientSign := ![.zero,.positive,.positive,.positive,.positive,.zero]

private theorem rateCorrect22_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns22_3 j) ((certificate22_3 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.i))
    suffices hh : HasSign .positive (p.i) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.i : ℝ)
    positivity
  · change HasSign .positive ((0 + (p.g * p.h)))
    suffices hh : HasSign .positive ((p.g * p.h)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.g * p.h) : ℝ)
    positivity
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .positive ((0 + p.h))
    suffices hh : HasSign .positive (p.h) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.h : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns22_3 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.negative,.zero,.unknown]

private theorem numeratorCorrect22_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns22_3 j) ((certificate22_3 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.f * p.h) + (p.g * p.h * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .unknown (((p.i * p.j) + (-1 * p.g * p.h * p.k)))
    suffices hh : HasSign .unknown (((p.i * p.j) + (-1 * p.g * p.h * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial

private def certificate22_5 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 22) 5 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,(-1 * p.b),p.c,0,0,0]
  numerator := ![p.a,0,0,(-1 * p.c * p.l),0,(-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k))]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ]
    ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns22_5 : Fin 6 → CoefficientSign := ![.zero,.negative,.positive,.zero,.zero,.positive]

private theorem rateCorrect22_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns22_5 j) ((certificate22_5 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.b)))
    suffices hh : HasSign .negative ((-1 * p.b)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.b) : ℝ) < 0
    have hp : 0 < (p.b : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((0 + p.c))
    suffices hh : HasSign .positive (p.c) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.c : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity

private def numeratorSigns22_5 : Fin 6 → CoefficientSign := ![.positive,.zero,.zero,.negative,.zero,.negative]

private theorem numeratorCorrect22_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns22_5 j) ((certificate22_5 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive (p.a)
    suffices hh : HasSign .positive (p.a) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.a : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.c * p.l))
    suffices hh : HasSign .negative ((-1 * p.c * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.c * p.l) : ℝ) < 0
    have hp : 0 < ((p.c * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.b * p.j) + (p.c * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate23_3 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 23) 3 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,p.i,(p.g * p.h),0,p.h,0]
  numerator := ![0,0,0,(-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)),0,((p.i * p.j) + (-1 * p.g * p.h * p.k))]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns23_3 : Fin 6 → CoefficientSign := ![.zero,.positive,.positive,.positive,.positive,.zero]

private theorem rateCorrect23_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns23_3 j) ((certificate23_3 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.i))
    suffices hh : HasSign .positive (p.i) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.i : ℝ)
    positivity
  · change HasSign .positive ((0 + (p.g * p.h)))
    suffices hh : HasSign .positive ((p.g * p.h)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.g * p.h) : ℝ)
    positivity
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .positive ((0 + p.h))
    suffices hh : HasSign .positive (p.h) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.h : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns23_3 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.negative,.zero,.unknown]

private theorem numeratorCorrect23_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns23_3 j) ((certificate23_3 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.f * p.h) + (p.g * p.h * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .unknown (((p.i * p.j) + (-1 * p.g * p.h * p.k)))
    suffices hh : HasSign .unknown (((p.i * p.j) + (-1 * p.g * p.h * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial

private def certificate23_5 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 23) 5 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![p.a,(-1 * p.b),(p.c + (p.a * p.e * p.g)),0,(p.a * p.e),0]
  numerator := ![0,0,0,((-1 * p.c * p.l) + (-1 * p.a * p.e * p.f) + (-1 * p.a * p.e * p.g * p.l)),0,(-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.a * p.e * p.g * p.k))]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns23_5 : Fin 6 → CoefficientSign := ![.positive,.negative,.positive,.zero,.positive,.positive]

private theorem rateCorrect23_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns23_5 j) ((certificate23_5 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((0 + p.a))
    suffices hh : HasSign .positive (p.a) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.a : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.b)))
    suffices hh : HasSign .negative ((-1 * p.b)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.b) : ℝ) < 0
    have hp : 0 < (p.b : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((0 + (p.c + (p.a * p.e * p.g))))
    suffices hh : HasSign .positive ((p.c + (p.a * p.e * p.g))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.c + (p.a * p.e * p.g)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + (p.a * p.e)))
    suffices hh : HasSign .positive ((p.a * p.e)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a * p.e) : ℝ)
    positivity
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity

private def numeratorSigns23_5 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.negative,.zero,.negative]

private theorem numeratorCorrect23_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns23_5 j) ((certificate23_5 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (((-1 * p.c * p.l) + (-1 * p.a * p.e * p.f) + (-1 * p.a * p.e * p.g * p.l)))
    suffices hh : HasSign .negative (((-1 * p.c * p.l) + (-1 * p.a * p.e * p.f) + (-1 * p.a * p.e * p.g * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.c * p.l) + (-1 * p.a * p.e * p.f) + (-1 * p.a * p.e * p.g * p.l)) : ℝ) < 0
    have hp : 0 < (((p.c * p.l) + (p.a * p.e * p.f) + (p.a * p.e * p.g * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.a * p.e * p.g * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.a * p.e * p.g * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.a * p.e * p.g * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k) + (p.a * p.e * p.g * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate24_0 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 24) 0 where
  scale := (1 + (p.f * p.h))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,(-1 * p.e * p.f),p.e,0]
  numerator := ![(-1 + (-1 * p.f * p.h)),(-1 * p.e * p.f * p.i),(p.e * p.g),0,0,((-1 * p.d) + (-1 * p.d * p.f * p.h))]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns24_0 : Fin 6 → CoefficientSign := ![.positive,.zero,.zero,.negative,.positive,.zero]

private theorem rateCorrect24_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns24_0 j) ((certificate24_0 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive (((1 + (p.f * p.h)) + 0))
    suffices hh : HasSign .positive ((1 + (p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.f * p.h)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.e * p.f)))
    suffices hh : HasSign .negative ((-1 * p.e * p.f)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.e * p.f) : ℝ) < 0
    have hp : 0 < ((p.e * p.f) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((0 + p.e))
    suffices hh : HasSign .positive (p.e) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.e : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns24_0 : Fin 6 → CoefficientSign := ![.negative,.negative,.positive,.zero,.zero,.negative]

private theorem numeratorCorrect24_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns24_0 j) ((certificate24_0 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((-1 + (-1 * p.f * p.h)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.f * p.h)) : ℝ) < 0
    have hp : 0 < ((1 + (p.f * p.h)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((-1 * p.e * p.f * p.i))
    suffices hh : HasSign .negative ((-1 * p.e * p.f * p.i)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.e * p.f * p.i) : ℝ) < 0
    have hp : 0 < ((p.e * p.f * p.i) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((p.e * p.g))
    suffices hh : HasSign .positive ((p.e * p.g)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.e * p.g) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (((-1 * p.d) + (-1 * p.d * p.f * p.h)))
    suffices hh : HasSign .negative (((-1 * p.d) + (-1 * p.d * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.d) + (-1 * p.d * p.f * p.h)) : ℝ) < 0
    have hp : 0 < ((p.d + (p.d * p.f * p.h)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate24_1 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 24) 1 where
  scale := (1 + (p.f * p.h))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,(-1 + (-1 * p.f * p.h)),0,0,0,(p.j + (p.f * p.h * p.j))]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns24_1 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.zero,.zero,.zero]

private theorem rateCorrect24_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns24_1 j) ((certificate24_1 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (((1 + (p.f * p.h)) + 0))
    suffices hh : HasSign .positive ((1 + (p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.f * p.h)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns24_1 : Fin 6 → CoefficientSign := ![.zero,.negative,.zero,.zero,.zero,.positive]

private theorem numeratorCorrect24_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns24_1 j) ((certificate24_1 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.f * p.h)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.f * p.h)) : ℝ) < 0
    have hp : 0 < ((1 + (p.f * p.h)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.j + (p.f * p.h * p.j)))
    suffices hh : HasSign .positive ((p.j + (p.f * p.h * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.j + (p.f * p.h * p.j)) : ℝ)
    positivity

private def certificate24_2 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 24) 2 where
  scale := (1 + (p.f * p.h))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,(-1 * p.l),(-1 * p.h * p.l),0]
  numerator := ![0,(-1 * p.i * p.l),(-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)),0,0,((-1 * p.k) + (-1 * p.f * p.h * p.k))]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns24_2 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.negative,.negative,.zero]

private theorem rateCorrect24_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns24_2 j) ((certificate24_2 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (((1 + (p.f * p.h)) + 0))
    suffices hh : HasSign .positive ((1 + (p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.f * p.h)) : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.l)))
    suffices hh : HasSign .negative ((-1 * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.l) : ℝ) < 0
    have hp : 0 < (p.l : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((0 + (-1 * p.h * p.l)))
    suffices hh : HasSign .negative ((-1 * p.h * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.h * p.l) : ℝ) < 0
    have hp : 0 < ((p.h * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns24_2 : Fin 6 → CoefficientSign := ![.zero,.negative,.negative,.zero,.zero,.negative]

private theorem numeratorCorrect24_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns24_2 j) ((certificate24_2 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.i * p.l))
    suffices hh : HasSign .negative ((-1 * p.i * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.i * p.l) : ℝ) < 0
    have hp : 0 < ((p.i * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.f * p.h) + (p.g * p.h * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (((-1 * p.k) + (-1 * p.f * p.h * p.k)))
    suffices hh : HasSign .negative (((-1 * p.k) + (-1 * p.f * p.h * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.k) + (-1 * p.f * p.h * p.k)) : ℝ) < 0
    have hp : 0 < ((p.k + (p.f * p.h * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate24_5 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 24) 5 where
  scale := (1 + (p.f * p.h))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![(p.a + (p.a * p.f * p.h)),((-1 * p.b) + (-1 * p.b * p.f * p.h)),(p.c + (p.c * p.f * p.h)),0,0,(-1 + (-1 * p.f * p.h))]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns24_5 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.zero,.zero,.positive]

private theorem rateCorrect24_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns24_5 j) ((certificate24_5 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (((1 + (p.f * p.h)) + 0))
    suffices hh : HasSign .positive ((1 + (p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.f * p.h)) : ℝ)
    positivity

private def numeratorSigns24_5 : Fin 6 → CoefficientSign := ![.positive,.negative,.positive,.zero,.zero,.negative]

private theorem numeratorCorrect24_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns24_5 j) ((certificate24_5 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((p.a + (p.a * p.f * p.h)))
    suffices hh : HasSign .positive ((p.a + (p.a * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a + (p.a * p.f * p.h)) : ℝ)
    positivity
  · change HasSign .negative (((-1 * p.b) + (-1 * p.b * p.f * p.h)))
    suffices hh : HasSign .negative (((-1 * p.b) + (-1 * p.b * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.b) + (-1 * p.b * p.f * p.h)) : ℝ) < 0
    have hp : 0 < ((p.b + (p.b * p.f * p.h)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((p.c + (p.c * p.f * p.h)))
    suffices hh : HasSign .positive ((p.c + (p.c * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.c + (p.c * p.f * p.h)) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.f * p.h)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.f * p.h)) : ℝ) < 0
    have hp : 0 < ((1 + (p.f * p.h)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate25_1 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 25) 1 where
  scale := (1 + (p.f * p.h))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,(-1 + (-1 * p.f * p.h)),0,0,0,(p.j + (p.f * p.h * p.j))]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns25_1 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.zero,.zero,.zero]

private theorem rateCorrect25_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns25_1 j) ((certificate25_1 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (((1 + (p.f * p.h)) + 0))
    suffices hh : HasSign .positive ((1 + (p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.f * p.h)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns25_1 : Fin 6 → CoefficientSign := ![.zero,.negative,.zero,.zero,.zero,.positive]

private theorem numeratorCorrect25_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns25_1 j) ((certificate25_1 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.f * p.h)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.f * p.h)) : ℝ) < 0
    have hp : 0 < ((1 + (p.f * p.h)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.j + (p.f * p.h * p.j)))
    suffices hh : HasSign .positive ((p.j + (p.f * p.h * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.j + (p.f * p.h * p.j)) : ℝ)
    positivity

private def certificate25_2 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 25) 2 where
  scale := (1 + (p.f * p.h))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,(-1 * p.l),(-1 * p.h * p.l),0]
  numerator := ![0,(-1 * p.i * p.l),(-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)),0,0,((-1 * p.k) + (-1 * p.f * p.h * p.k))]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns25_2 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.negative,.negative,.zero]

private theorem rateCorrect25_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns25_2 j) ((certificate25_2 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (((1 + (p.f * p.h)) + 0))
    suffices hh : HasSign .positive ((1 + (p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.f * p.h)) : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.l)))
    suffices hh : HasSign .negative ((-1 * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.l) : ℝ) < 0
    have hp : 0 < (p.l : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((0 + (-1 * p.h * p.l)))
    suffices hh : HasSign .negative ((-1 * p.h * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.h * p.l) : ℝ) < 0
    have hp : 0 < ((p.h * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns25_2 : Fin 6 → CoefficientSign := ![.zero,.negative,.negative,.zero,.zero,.negative]

private theorem numeratorCorrect25_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns25_2 j) ((certificate25_2 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.i * p.l))
    suffices hh : HasSign .negative ((-1 * p.i * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.i * p.l) : ℝ) < 0
    have hp : 0 < ((p.i * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.f * p.h) + (p.g * p.h * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (((-1 * p.k) + (-1 * p.f * p.h * p.k)))
    suffices hh : HasSign .negative (((-1 * p.k) + (-1 * p.f * p.h * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.k) + (-1 * p.f * p.h * p.k)) : ℝ) < 0
    have hp : 0 < ((p.k + (p.f * p.h * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate25_5 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 25) 5 where
  scale := (1 + (p.f * p.h))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![(p.a + (p.a * p.f * p.h)),0,0,(-1 * p.a * p.e * p.f),(p.a * p.e),0]
  numerator := ![0,((-1 * p.b) + (-1 * p.b * p.f * p.h) + (-1 * p.a * p.e * p.f * p.i)),(p.c + (p.a * p.e * p.g) + (p.c * p.f * p.h)),0,0,(-1 + (-1 * p.a * p.d) + (-1 * p.f * p.h) + (-1 * p.a * p.d * p.f * p.h))]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns25_5 : Fin 6 → CoefficientSign := ![.positive,.zero,.zero,.negative,.positive,.positive]

private theorem rateCorrect25_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns25_5 j) ((certificate25_5 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((0 + (p.a + (p.a * p.f * p.h))))
    suffices hh : HasSign .positive ((p.a + (p.a * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a + (p.a * p.f * p.h)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.a * p.e * p.f)))
    suffices hh : HasSign .negative ((-1 * p.a * p.e * p.f)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.a * p.e * p.f) : ℝ) < 0
    have hp : 0 < ((p.a * p.e * p.f) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((0 + (p.a * p.e)))
    suffices hh : HasSign .positive ((p.a * p.e)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a * p.e) : ℝ)
    positivity
  · change HasSign .positive (((1 + (p.f * p.h)) + 0))
    suffices hh : HasSign .positive ((1 + (p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.f * p.h)) : ℝ)
    positivity

private def numeratorSigns25_5 : Fin 6 → CoefficientSign := ![.zero,.negative,.positive,.zero,.zero,.negative]

private theorem numeratorCorrect25_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns25_5 j) ((certificate25_5 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (((-1 * p.b) + (-1 * p.b * p.f * p.h) + (-1 * p.a * p.e * p.f * p.i)))
    suffices hh : HasSign .negative (((-1 * p.b) + (-1 * p.b * p.f * p.h) + (-1 * p.a * p.e * p.f * p.i))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.b) + (-1 * p.b * p.f * p.h) + (-1 * p.a * p.e * p.f * p.i)) : ℝ) < 0
    have hp : 0 < ((p.b + (p.b * p.f * p.h) + (p.a * p.e * p.f * p.i)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((p.c + (p.a * p.e * p.g) + (p.c * p.f * p.h)))
    suffices hh : HasSign .positive ((p.c + (p.a * p.e * p.g) + (p.c * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.c + (p.a * p.e * p.g) + (p.c * p.f * p.h)) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.f * p.h) + (-1 * p.a * p.d * p.f * p.h)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.f * p.h) + (-1 * p.a * p.d * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.f * p.h) + (-1 * p.a * p.d * p.f * p.h)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.f * p.h) + (p.a * p.d * p.f * p.h)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate26_0 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 26) 0 where
  scale := (1 + (p.f * p.h))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,(-1 * p.e * p.f * p.i),0,(-1 * p.e * p.f),p.e,0]
  numerator := ![(-1 + (-1 * p.f * p.h)),0,(p.e * p.g),0,0,((-1 * p.d) + (-1 * p.d * p.f * p.h) + (-1 * p.e * p.f * p.i * p.j))]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns26_0 : Fin 6 → CoefficientSign := ![.positive,.negative,.zero,.negative,.positive,.zero]

private theorem rateCorrect26_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns26_0 j) ((certificate26_0 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive (((1 + (p.f * p.h)) + 0))
    suffices hh : HasSign .positive ((1 + (p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.f * p.h)) : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.e * p.f * p.i)))
    suffices hh : HasSign .negative ((-1 * p.e * p.f * p.i)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.e * p.f * p.i) : ℝ) < 0
    have hp : 0 < ((p.e * p.f * p.i) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.e * p.f)))
    suffices hh : HasSign .negative ((-1 * p.e * p.f)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.e * p.f) : ℝ) < 0
    have hp : 0 < ((p.e * p.f) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((0 + p.e))
    suffices hh : HasSign .positive (p.e) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.e : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns26_0 : Fin 6 → CoefficientSign := ![.negative,.zero,.positive,.zero,.zero,.negative]

private theorem numeratorCorrect26_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns26_0 j) ((certificate26_0 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((-1 + (-1 * p.f * p.h)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.f * p.h)) : ℝ) < 0
    have hp : 0 < ((1 + (p.f * p.h)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.e * p.g))
    suffices hh : HasSign .positive ((p.e * p.g)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.e * p.g) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (((-1 * p.d) + (-1 * p.d * p.f * p.h) + (-1 * p.e * p.f * p.i * p.j)))
    suffices hh : HasSign .negative (((-1 * p.d) + (-1 * p.d * p.f * p.h) + (-1 * p.e * p.f * p.i * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.d) + (-1 * p.d * p.f * p.h) + (-1 * p.e * p.f * p.i * p.j)) : ℝ) < 0
    have hp : 0 < ((p.d + (p.d * p.f * p.h) + (p.e * p.f * p.i * p.j)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate26_2 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 26) 2 where
  scale := (1 + (p.f * p.h))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,(-1 * p.i * p.l),0,(-1 * p.l),(-1 * p.h * p.l),0]
  numerator := ![0,0,(-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)),0,0,((-1 * p.k) + (-1 * p.f * p.h * p.k) + (-1 * p.i * p.j * p.l))]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns26_2 : Fin 6 → CoefficientSign := ![.zero,.negative,.positive,.negative,.negative,.zero]

private theorem rateCorrect26_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns26_2 j) ((certificate26_2 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.i * p.l)))
    suffices hh : HasSign .negative ((-1 * p.i * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.i * p.l) : ℝ) < 0
    have hp : 0 < ((p.i * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive (((1 + (p.f * p.h)) + 0))
    suffices hh : HasSign .positive ((1 + (p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.f * p.h)) : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.l)))
    suffices hh : HasSign .negative ((-1 * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.l) : ℝ) < 0
    have hp : 0 < (p.l : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((0 + (-1 * p.h * p.l)))
    suffices hh : HasSign .negative ((-1 * p.h * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.h * p.l) : ℝ) < 0
    have hp : 0 < ((p.h * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns26_2 : Fin 6 → CoefficientSign := ![.zero,.zero,.negative,.zero,.zero,.negative]

private theorem numeratorCorrect26_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns26_2 j) ((certificate26_2 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.f * p.h) + (p.g * p.h * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (((-1 * p.k) + (-1 * p.f * p.h * p.k) + (-1 * p.i * p.j * p.l)))
    suffices hh : HasSign .negative (((-1 * p.k) + (-1 * p.f * p.h * p.k) + (-1 * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.k) + (-1 * p.f * p.h * p.k) + (-1 * p.i * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((p.k + (p.f * p.h * p.k) + (p.i * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate26_5 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 26) 5 where
  scale := (1 + (p.f * p.h))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,((-1 * p.b) + (-1 * p.b * p.f * p.h)),0,0,0,0]
  numerator := ![(p.a + (p.a * p.f * p.h)),0,(p.c + (p.c * p.f * p.h)),0,0,(-1 + (-1 * p.b * p.j) + (-1 * p.f * p.h) + (-1 * p.b * p.f * p.h * p.j))]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns26_5 : Fin 6 → CoefficientSign := ![.zero,.negative,.zero,.zero,.zero,.positive]

private theorem rateCorrect26_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns26_5 j) ((certificate26_5 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + ((-1 * p.b) + (-1 * p.b * p.f * p.h))))
    suffices hh : HasSign .negative (((-1 * p.b) + (-1 * p.b * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.b) + (-1 * p.b * p.f * p.h)) : ℝ) < 0
    have hp : 0 < ((p.b + (p.b * p.f * p.h)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (((1 + (p.f * p.h)) + 0))
    suffices hh : HasSign .positive ((1 + (p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.f * p.h)) : ℝ)
    positivity

private def numeratorSigns26_5 : Fin 6 → CoefficientSign := ![.positive,.zero,.positive,.zero,.zero,.negative]

private theorem numeratorCorrect26_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns26_5 j) ((certificate26_5 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((p.a + (p.a * p.f * p.h)))
    suffices hh : HasSign .positive ((p.a + (p.a * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a + (p.a * p.f * p.h)) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.c + (p.c * p.f * p.h)))
    suffices hh : HasSign .positive ((p.c + (p.c * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.c + (p.c * p.f * p.h)) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.f * p.h) + (-1 * p.b * p.f * p.h * p.j)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.f * p.h) + (-1 * p.b * p.f * p.h * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.b * p.j) + (-1 * p.f * p.h) + (-1 * p.b * p.f * p.h * p.j)) : ℝ) < 0
    have hp : 0 < ((1 + (p.b * p.j) + (p.f * p.h) + (p.b * p.f * p.h * p.j)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate27_2 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 27) 2 where
  scale := (1 + (p.f * p.h))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,(-1 * p.i * p.l),0,(-1 * p.l),(-1 * p.h * p.l),0]
  numerator := ![0,0,(-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)),0,0,((-1 * p.k) + (-1 * p.f * p.h * p.k) + (-1 * p.i * p.j * p.l))]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns27_2 : Fin 6 → CoefficientSign := ![.zero,.negative,.positive,.negative,.negative,.zero]

private theorem rateCorrect27_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns27_2 j) ((certificate27_2 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.i * p.l)))
    suffices hh : HasSign .negative ((-1 * p.i * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.i * p.l) : ℝ) < 0
    have hp : 0 < ((p.i * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive (((1 + (p.f * p.h)) + 0))
    suffices hh : HasSign .positive ((1 + (p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.f * p.h)) : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.l)))
    suffices hh : HasSign .negative ((-1 * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.l) : ℝ) < 0
    have hp : 0 < (p.l : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((0 + (-1 * p.h * p.l)))
    suffices hh : HasSign .negative ((-1 * p.h * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.h * p.l) : ℝ) < 0
    have hp : 0 < ((p.h * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns27_2 : Fin 6 → CoefficientSign := ![.zero,.zero,.negative,.zero,.zero,.negative]

private theorem numeratorCorrect27_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns27_2 j) ((certificate27_2 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.f * p.h) + (p.g * p.h * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (((-1 * p.k) + (-1 * p.f * p.h * p.k) + (-1 * p.i * p.j * p.l)))
    suffices hh : HasSign .negative (((-1 * p.k) + (-1 * p.f * p.h * p.k) + (-1 * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.k) + (-1 * p.f * p.h * p.k) + (-1 * p.i * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((p.k + (p.f * p.h * p.k) + (p.i * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate27_5 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 27) 5 where
  scale := (1 + (p.f * p.h))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![(p.a + (p.a * p.f * p.h)),((-1 * p.b) + (-1 * p.b * p.f * p.h) + (-1 * p.a * p.e * p.f * p.i)),0,(-1 * p.a * p.e * p.f),(p.a * p.e),0]
  numerator := ![0,0,(p.c + (p.a * p.e * p.g) + (p.c * p.f * p.h)),0,0,(-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.f * p.h) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.a * p.e * p.f * p.i * p.j))]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns27_5 : Fin 6 → CoefficientSign := ![.positive,.negative,.zero,.negative,.positive,.positive]

private theorem rateCorrect27_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns27_5 j) ((certificate27_5 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((0 + (p.a + (p.a * p.f * p.h))))
    suffices hh : HasSign .positive ((p.a + (p.a * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a + (p.a * p.f * p.h)) : ℝ)
    positivity
  · change HasSign .negative ((0 + ((-1 * p.b) + (-1 * p.b * p.f * p.h) + (-1 * p.a * p.e * p.f * p.i))))
    suffices hh : HasSign .negative (((-1 * p.b) + (-1 * p.b * p.f * p.h) + (-1 * p.a * p.e * p.f * p.i))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.b) + (-1 * p.b * p.f * p.h) + (-1 * p.a * p.e * p.f * p.i)) : ℝ) < 0
    have hp : 0 < ((p.b + (p.b * p.f * p.h) + (p.a * p.e * p.f * p.i)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.a * p.e * p.f)))
    suffices hh : HasSign .negative ((-1 * p.a * p.e * p.f)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.a * p.e * p.f) : ℝ) < 0
    have hp : 0 < ((p.a * p.e * p.f) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((0 + (p.a * p.e)))
    suffices hh : HasSign .positive ((p.a * p.e)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a * p.e) : ℝ)
    positivity
  · change HasSign .positive (((1 + (p.f * p.h)) + 0))
    suffices hh : HasSign .positive ((1 + (p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.f * p.h)) : ℝ)
    positivity

private def numeratorSigns27_5 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.zero,.zero,.negative]

private theorem numeratorCorrect27_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns27_5 j) ((certificate27_5 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.c + (p.a * p.e * p.g) + (p.c * p.f * p.h)))
    suffices hh : HasSign .positive ((p.c + (p.a * p.e * p.g) + (p.c * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.c + (p.a * p.e * p.g) + (p.c * p.f * p.h)) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.f * p.h) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.a * p.e * p.f * p.i * p.j)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.f * p.h) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.a * p.e * p.f * p.i * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.f * p.h) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.a * p.e * p.f * p.i * p.j)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.b * p.j) + (p.f * p.h) + (p.a * p.d * p.f * p.h) + (p.b * p.f * p.h * p.j) + (p.a * p.e * p.f * p.i * p.j)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate28_0 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 28) 0 where
  scale := (1 + (p.f * p.h) + (p.g * p.h * p.l))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,(p.e * p.g),((-1 * p.e * p.f) + (-1 * p.e * p.g * p.l)),p.e,0]
  numerator := ![(-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)),((-1 * p.e * p.f * p.i) + (-1 * p.e * p.g * p.i * p.l)),0,0,0,((-1 * p.d) + (-1 * p.d * p.f * p.h) + (-1 * p.e * p.g * p.k) + (-1 * p.d * p.g * p.h * p.l))]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns28_0 : Fin 6 → CoefficientSign := ![.positive,.zero,.positive,.negative,.positive,.zero]

private theorem rateCorrect28_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns28_0 j) ((certificate28_0 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive (((1 + (p.f * p.h) + (p.g * p.h * p.l)) + 0))
    suffices hh : HasSign .positive ((1 + (p.f * p.h) + (p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.f * p.h) + (p.g * p.h * p.l)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + (p.e * p.g)))
    suffices hh : HasSign .positive ((p.e * p.g)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.e * p.g) : ℝ)
    positivity
  · change HasSign .negative ((0 + ((-1 * p.e * p.f) + (-1 * p.e * p.g * p.l))))
    suffices hh : HasSign .negative (((-1 * p.e * p.f) + (-1 * p.e * p.g * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.e * p.f) + (-1 * p.e * p.g * p.l)) : ℝ) < 0
    have hp : 0 < (((p.e * p.f) + (p.e * p.g * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((0 + p.e))
    suffices hh : HasSign .positive (p.e) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.e : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns28_0 : Fin 6 → CoefficientSign := ![.negative,.negative,.zero,.zero,.zero,.negative]

private theorem numeratorCorrect28_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns28_0 j) ((certificate28_0 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.f * p.h) + (p.g * p.h * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative (((-1 * p.e * p.f * p.i) + (-1 * p.e * p.g * p.i * p.l)))
    suffices hh : HasSign .negative (((-1 * p.e * p.f * p.i) + (-1 * p.e * p.g * p.i * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.e * p.f * p.i) + (-1 * p.e * p.g * p.i * p.l)) : ℝ) < 0
    have hp : 0 < (((p.e * p.f * p.i) + (p.e * p.g * p.i * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (((-1 * p.d) + (-1 * p.d * p.f * p.h) + (-1 * p.e * p.g * p.k) + (-1 * p.d * p.g * p.h * p.l)))
    suffices hh : HasSign .negative (((-1 * p.d) + (-1 * p.d * p.f * p.h) + (-1 * p.e * p.g * p.k) + (-1 * p.d * p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.d) + (-1 * p.d * p.f * p.h) + (-1 * p.e * p.g * p.k) + (-1 * p.d * p.g * p.h * p.l)) : ℝ) < 0
    have hp : 0 < ((p.d + (p.d * p.f * p.h) + (p.e * p.g * p.k) + (p.d * p.g * p.h * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate28_1 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 28) 1 where
  scale := (1 + (p.f * p.h) + (p.g * p.h * p.l))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,(-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)),0,0,0,(p.j + (p.f * p.h * p.j) + (p.g * p.h * p.j * p.l))]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns28_1 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.zero,.zero,.zero]

private theorem rateCorrect28_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns28_1 j) ((certificate28_1 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (((1 + (p.f * p.h) + (p.g * p.h * p.l)) + 0))
    suffices hh : HasSign .positive ((1 + (p.f * p.h) + (p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.f * p.h) + (p.g * p.h * p.l)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns28_1 : Fin 6 → CoefficientSign := ![.zero,.negative,.zero,.zero,.zero,.positive]

private theorem numeratorCorrect28_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns28_1 j) ((certificate28_1 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.f * p.h) + (p.g * p.h * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.j + (p.f * p.h * p.j) + (p.g * p.h * p.j * p.l)))
    suffices hh : HasSign .positive ((p.j + (p.f * p.h * p.j) + (p.g * p.h * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.j + (p.f * p.h * p.j) + (p.g * p.h * p.j * p.l)) : ℝ)
    positivity

private def certificate28_5 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 28) 5 where
  scale := (1 + (p.f * p.h) + (p.g * p.h * p.l))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,(p.c + (p.c * p.f * p.h)),(-1 * p.c * p.l),(-1 * p.c * p.h * p.l),0]
  numerator := ![(p.a + (p.a * p.f * p.h) + (p.a * p.g * p.h * p.l)),((-1 * p.b) + (-1 * p.b * p.f * p.h) + (-1 * p.c * p.i * p.l) + (-1 * p.b * p.g * p.h * p.l)),0,0,0,(-1 + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.c * p.f * p.h * p.k))]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns28_5 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.negative,.negative,.positive]

private theorem rateCorrect28_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns28_5 j) ((certificate28_5 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + (p.c + (p.c * p.f * p.h))))
    suffices hh : HasSign .positive ((p.c + (p.c * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.c + (p.c * p.f * p.h)) : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.c * p.l)))
    suffices hh : HasSign .negative ((-1 * p.c * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.c * p.l) : ℝ) < 0
    have hp : 0 < ((p.c * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((0 + (-1 * p.c * p.h * p.l)))
    suffices hh : HasSign .negative ((-1 * p.c * p.h * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.c * p.h * p.l) : ℝ) < 0
    have hp : 0 < ((p.c * p.h * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive (((1 + (p.f * p.h) + (p.g * p.h * p.l)) + 0))
    suffices hh : HasSign .positive ((1 + (p.f * p.h) + (p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.f * p.h) + (p.g * p.h * p.l)) : ℝ)
    positivity

private def numeratorSigns28_5 : Fin 6 → CoefficientSign := ![.positive,.negative,.zero,.zero,.zero,.negative]

private theorem numeratorCorrect28_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns28_5 j) ((certificate28_5 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((p.a + (p.a * p.f * p.h) + (p.a * p.g * p.h * p.l)))
    suffices hh : HasSign .positive ((p.a + (p.a * p.f * p.h) + (p.a * p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a + (p.a * p.f * p.h) + (p.a * p.g * p.h * p.l)) : ℝ)
    positivity
  · change HasSign .negative (((-1 * p.b) + (-1 * p.b * p.f * p.h) + (-1 * p.c * p.i * p.l) + (-1 * p.b * p.g * p.h * p.l)))
    suffices hh : HasSign .negative (((-1 * p.b) + (-1 * p.b * p.f * p.h) + (-1 * p.c * p.i * p.l) + (-1 * p.b * p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.b) + (-1 * p.b * p.f * p.h) + (-1 * p.c * p.i * p.l) + (-1 * p.b * p.g * p.h * p.l)) : ℝ) < 0
    have hp : 0 < ((p.b + (p.b * p.f * p.h) + (p.c * p.i * p.l) + (p.b * p.g * p.h * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.c * p.f * p.h * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.c * p.f * p.h * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.c * p.f * p.h * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.c * p.f * p.h * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate29_1 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 29) 1 where
  scale := (1 + (p.f * p.h) + (p.g * p.h * p.l))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,(-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)),0,0,0,(p.j + (p.f * p.h * p.j) + (p.g * p.h * p.j * p.l))]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns29_1 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.zero,.zero,.zero]

private theorem rateCorrect29_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns29_1 j) ((certificate29_1 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (((1 + (p.f * p.h) + (p.g * p.h * p.l)) + 0))
    suffices hh : HasSign .positive ((1 + (p.f * p.h) + (p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.f * p.h) + (p.g * p.h * p.l)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns29_1 : Fin 6 → CoefficientSign := ![.zero,.negative,.zero,.zero,.zero,.positive]

private theorem numeratorCorrect29_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns29_1 j) ((certificate29_1 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.f * p.h) + (p.g * p.h * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.j + (p.f * p.h * p.j) + (p.g * p.h * p.j * p.l)))
    suffices hh : HasSign .positive ((p.j + (p.f * p.h * p.j) + (p.g * p.h * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.j + (p.f * p.h * p.j) + (p.g * p.h * p.j * p.l)) : ℝ)
    positivity

private def certificate29_5 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 29) 5 where
  scale := (1 + (p.f * p.h) + (p.g * p.h * p.l))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![(p.a + (p.a * p.f * p.h) + (p.a * p.g * p.h * p.l)),0,(p.c + (p.a * p.e * p.g) + (p.c * p.f * p.h)),((-1 * p.c * p.l) + (-1 * p.a * p.e * p.f) + (-1 * p.a * p.e * p.g * p.l)),((p.a * p.e) + (-1 * p.c * p.h * p.l)),0]
  numerator := ![0,((-1 * p.b) + (-1 * p.b * p.f * p.h) + (-1 * p.c * p.i * p.l) + (-1 * p.a * p.e * p.f * p.i) + (-1 * p.b * p.g * p.h * p.l) + (-1 * p.a * p.e * p.g * p.i * p.l)),0,0,0,(-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.a * p.d * p.g * p.h * p.l))]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns29_5 : Fin 6 → CoefficientSign := ![.positive,.zero,.positive,.negative,.unknown,.positive]

private theorem rateCorrect29_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns29_5 j) ((certificate29_5 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((0 + (p.a + (p.a * p.f * p.h) + (p.a * p.g * p.h * p.l))))
    suffices hh : HasSign .positive ((p.a + (p.a * p.f * p.h) + (p.a * p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a + (p.a * p.f * p.h) + (p.a * p.g * p.h * p.l)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + (p.c + (p.a * p.e * p.g) + (p.c * p.f * p.h))))
    suffices hh : HasSign .positive ((p.c + (p.a * p.e * p.g) + (p.c * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.c + (p.a * p.e * p.g) + (p.c * p.f * p.h)) : ℝ)
    positivity
  · change HasSign .negative ((0 + ((-1 * p.c * p.l) + (-1 * p.a * p.e * p.f) + (-1 * p.a * p.e * p.g * p.l))))
    suffices hh : HasSign .negative (((-1 * p.c * p.l) + (-1 * p.a * p.e * p.f) + (-1 * p.a * p.e * p.g * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.c * p.l) + (-1 * p.a * p.e * p.f) + (-1 * p.a * p.e * p.g * p.l)) : ℝ) < 0
    have hp : 0 < (((p.c * p.l) + (p.a * p.e * p.f) + (p.a * p.e * p.g * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .unknown ((0 + ((p.a * p.e) + (-1 * p.c * p.h * p.l))))
    suffices hh : HasSign .unknown (((p.a * p.e) + (-1 * p.c * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .positive (((1 + (p.f * p.h) + (p.g * p.h * p.l)) + 0))
    suffices hh : HasSign .positive ((1 + (p.f * p.h) + (p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.f * p.h) + (p.g * p.h * p.l)) : ℝ)
    positivity

private def numeratorSigns29_5 : Fin 6 → CoefficientSign := ![.zero,.negative,.zero,.zero,.zero,.negative]

private theorem numeratorCorrect29_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns29_5 j) ((certificate29_5 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (((-1 * p.b) + (-1 * p.b * p.f * p.h) + (-1 * p.c * p.i * p.l) + (-1 * p.a * p.e * p.f * p.i) + (-1 * p.b * p.g * p.h * p.l) + (-1 * p.a * p.e * p.g * p.i * p.l)))
    suffices hh : HasSign .negative (((-1 * p.b) + (-1 * p.b * p.f * p.h) + (-1 * p.c * p.i * p.l) + (-1 * p.a * p.e * p.f * p.i) + (-1 * p.b * p.g * p.h * p.l) + (-1 * p.a * p.e * p.g * p.i * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.b) + (-1 * p.b * p.f * p.h) + (-1 * p.c * p.i * p.l) + (-1 * p.a * p.e * p.f * p.i) + (-1 * p.b * p.g * p.h * p.l) + (-1 * p.a * p.e * p.g * p.i * p.l)) : ℝ) < 0
    have hp : 0 < ((p.b + (p.b * p.f * p.h) + (p.c * p.i * p.l) + (p.a * p.e * p.f * p.i) + (p.b * p.g * p.h * p.l) + (p.a * p.e * p.g * p.i * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.a * p.d * p.g * p.h * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.a * p.d * p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.a * p.d * p.g * p.h * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.a * p.d * p.f * p.h) + (p.a * p.e * p.g * p.k) + (p.c * p.f * p.h * p.k) + (p.a * p.d * p.g * p.h * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate30_0 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 30) 0 where
  scale := (1 + (p.f * p.h) + (p.g * p.h * p.l))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,((-1 * p.e * p.f * p.i) + (-1 * p.e * p.g * p.i * p.l)),(p.e * p.g),((-1 * p.e * p.f) + (-1 * p.e * p.g * p.l)),p.e,0]
  numerator := ![(-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)),0,0,0,0,((-1 * p.d) + (-1 * p.d * p.f * p.h) + (-1 * p.e * p.g * p.k) + (-1 * p.d * p.g * p.h * p.l) + (-1 * p.e * p.f * p.i * p.j) + (-1 * p.e * p.g * p.i * p.j * p.l))]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns30_0 : Fin 6 → CoefficientSign := ![.positive,.negative,.positive,.negative,.positive,.zero]

private theorem rateCorrect30_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns30_0 j) ((certificate30_0 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive (((1 + (p.f * p.h) + (p.g * p.h * p.l)) + 0))
    suffices hh : HasSign .positive ((1 + (p.f * p.h) + (p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.f * p.h) + (p.g * p.h * p.l)) : ℝ)
    positivity
  · change HasSign .negative ((0 + ((-1 * p.e * p.f * p.i) + (-1 * p.e * p.g * p.i * p.l))))
    suffices hh : HasSign .negative (((-1 * p.e * p.f * p.i) + (-1 * p.e * p.g * p.i * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.e * p.f * p.i) + (-1 * p.e * p.g * p.i * p.l)) : ℝ) < 0
    have hp : 0 < (((p.e * p.f * p.i) + (p.e * p.g * p.i * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((0 + (p.e * p.g)))
    suffices hh : HasSign .positive ((p.e * p.g)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.e * p.g) : ℝ)
    positivity
  · change HasSign .negative ((0 + ((-1 * p.e * p.f) + (-1 * p.e * p.g * p.l))))
    suffices hh : HasSign .negative (((-1 * p.e * p.f) + (-1 * p.e * p.g * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.e * p.f) + (-1 * p.e * p.g * p.l)) : ℝ) < 0
    have hp : 0 < (((p.e * p.f) + (p.e * p.g * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((0 + p.e))
    suffices hh : HasSign .positive (p.e) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.e : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns30_0 : Fin 6 → CoefficientSign := ![.negative,.zero,.zero,.zero,.zero,.negative]

private theorem numeratorCorrect30_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns30_0 j) ((certificate30_0 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.f * p.h) + (p.g * p.h * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (((-1 * p.d) + (-1 * p.d * p.f * p.h) + (-1 * p.e * p.g * p.k) + (-1 * p.d * p.g * p.h * p.l) + (-1 * p.e * p.f * p.i * p.j) + (-1 * p.e * p.g * p.i * p.j * p.l)))
    suffices hh : HasSign .negative (((-1 * p.d) + (-1 * p.d * p.f * p.h) + (-1 * p.e * p.g * p.k) + (-1 * p.d * p.g * p.h * p.l) + (-1 * p.e * p.f * p.i * p.j) + (-1 * p.e * p.g * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.d) + (-1 * p.d * p.f * p.h) + (-1 * p.e * p.g * p.k) + (-1 * p.d * p.g * p.h * p.l) + (-1 * p.e * p.f * p.i * p.j) + (-1 * p.e * p.g * p.i * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((p.d + (p.d * p.f * p.h) + (p.e * p.g * p.k) + (p.d * p.g * p.h * p.l) + (p.e * p.f * p.i * p.j) + (p.e * p.g * p.i * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate30_5 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 30) 5 where
  scale := (1 + (p.f * p.h) + (p.g * p.h * p.l))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,((-1 * p.b) + (-1 * p.b * p.f * p.h) + (-1 * p.c * p.i * p.l) + (-1 * p.b * p.g * p.h * p.l)),(p.c + (p.c * p.f * p.h)),(-1 * p.c * p.l),(-1 * p.c * p.h * p.l),0]
  numerator := ![(p.a + (p.a * p.f * p.h) + (p.a * p.g * p.h * p.l)),0,0,0,0,(-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.b * p.g * p.h * p.j * p.l))]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns30_5 : Fin 6 → CoefficientSign := ![.zero,.negative,.positive,.negative,.negative,.positive]

private theorem rateCorrect30_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns30_5 j) ((certificate30_5 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + ((-1 * p.b) + (-1 * p.b * p.f * p.h) + (-1 * p.c * p.i * p.l) + (-1 * p.b * p.g * p.h * p.l))))
    suffices hh : HasSign .negative (((-1 * p.b) + (-1 * p.b * p.f * p.h) + (-1 * p.c * p.i * p.l) + (-1 * p.b * p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.b) + (-1 * p.b * p.f * p.h) + (-1 * p.c * p.i * p.l) + (-1 * p.b * p.g * p.h * p.l)) : ℝ) < 0
    have hp : 0 < ((p.b + (p.b * p.f * p.h) + (p.c * p.i * p.l) + (p.b * p.g * p.h * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((0 + (p.c + (p.c * p.f * p.h))))
    suffices hh : HasSign .positive ((p.c + (p.c * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.c + (p.c * p.f * p.h)) : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.c * p.l)))
    suffices hh : HasSign .negative ((-1 * p.c * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.c * p.l) : ℝ) < 0
    have hp : 0 < ((p.c * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((0 + (-1 * p.c * p.h * p.l)))
    suffices hh : HasSign .negative ((-1 * p.c * p.h * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.c * p.h * p.l) : ℝ) < 0
    have hp : 0 < ((p.c * p.h * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive (((1 + (p.f * p.h) + (p.g * p.h * p.l)) + 0))
    suffices hh : HasSign .positive ((1 + (p.f * p.h) + (p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.f * p.h) + (p.g * p.h * p.l)) : ℝ)
    positivity

private def numeratorSigns30_5 : Fin 6 → CoefficientSign := ![.positive,.zero,.zero,.zero,.zero,.negative]

private theorem numeratorCorrect30_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns30_5 j) ((certificate30_5 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((p.a + (p.a * p.f * p.h) + (p.a * p.g * p.h * p.l)))
    suffices hh : HasSign .positive ((p.a + (p.a * p.f * p.h) + (p.a * p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a + (p.a * p.f * p.h) + (p.a * p.g * p.h * p.l)) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.b * p.g * p.h * p.j * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.b * p.g * p.h * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.b * p.g * p.h * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.b * p.j) + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.b * p.f * p.h * p.j) + (p.c * p.f * p.h * p.k) + (p.c * p.i * p.j * p.l) + (p.b * p.g * p.h * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate31_5 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 31) 5 where
  scale := (1 + (p.f * p.h) + (p.g * p.h * p.l))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![(p.a + (p.a * p.f * p.h) + (p.a * p.g * p.h * p.l)),((-1 * p.b) + (-1 * p.b * p.f * p.h) + (-1 * p.c * p.i * p.l) + (-1 * p.a * p.e * p.f * p.i) + (-1 * p.b * p.g * p.h * p.l) + (-1 * p.a * p.e * p.g * p.i * p.l)),(p.c + (p.a * p.e * p.g) + (p.c * p.f * p.h)),((-1 * p.c * p.l) + (-1 * p.a * p.e * p.f) + (-1 * p.a * p.e * p.g * p.l)),((p.a * p.e) + (-1 * p.c * p.h * p.l)),0]
  numerator := ![0,0,0,0,0,(-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.a * p.d * p.g * p.h * p.l) + (-1 * p.a * p.e * p.f * p.i * p.j) + (-1 * p.b * p.g * p.h * p.j * p.l) + (-1 * p.a * p.e * p.g * p.i * p.j * p.l))]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)

private def rateSigns31_5 : Fin 6 → CoefficientSign := ![.positive,.negative,.positive,.negative,.unknown,.positive]

private theorem rateCorrect31_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns31_5 j) ((certificate31_5 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((0 + (p.a + (p.a * p.f * p.h) + (p.a * p.g * p.h * p.l))))
    suffices hh : HasSign .positive ((p.a + (p.a * p.f * p.h) + (p.a * p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a + (p.a * p.f * p.h) + (p.a * p.g * p.h * p.l)) : ℝ)
    positivity
  · change HasSign .negative ((0 + ((-1 * p.b) + (-1 * p.b * p.f * p.h) + (-1 * p.c * p.i * p.l) + (-1 * p.a * p.e * p.f * p.i) + (-1 * p.b * p.g * p.h * p.l) + (-1 * p.a * p.e * p.g * p.i * p.l))))
    suffices hh : HasSign .negative (((-1 * p.b) + (-1 * p.b * p.f * p.h) + (-1 * p.c * p.i * p.l) + (-1 * p.a * p.e * p.f * p.i) + (-1 * p.b * p.g * p.h * p.l) + (-1 * p.a * p.e * p.g * p.i * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.b) + (-1 * p.b * p.f * p.h) + (-1 * p.c * p.i * p.l) + (-1 * p.a * p.e * p.f * p.i) + (-1 * p.b * p.g * p.h * p.l) + (-1 * p.a * p.e * p.g * p.i * p.l)) : ℝ) < 0
    have hp : 0 < ((p.b + (p.b * p.f * p.h) + (p.c * p.i * p.l) + (p.a * p.e * p.f * p.i) + (p.b * p.g * p.h * p.l) + (p.a * p.e * p.g * p.i * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((0 + (p.c + (p.a * p.e * p.g) + (p.c * p.f * p.h))))
    suffices hh : HasSign .positive ((p.c + (p.a * p.e * p.g) + (p.c * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.c + (p.a * p.e * p.g) + (p.c * p.f * p.h)) : ℝ)
    positivity
  · change HasSign .negative ((0 + ((-1 * p.c * p.l) + (-1 * p.a * p.e * p.f) + (-1 * p.a * p.e * p.g * p.l))))
    suffices hh : HasSign .negative (((-1 * p.c * p.l) + (-1 * p.a * p.e * p.f) + (-1 * p.a * p.e * p.g * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.c * p.l) + (-1 * p.a * p.e * p.f) + (-1 * p.a * p.e * p.g * p.l)) : ℝ) < 0
    have hp : 0 < (((p.c * p.l) + (p.a * p.e * p.f) + (p.a * p.e * p.g * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .unknown ((0 + ((p.a * p.e) + (-1 * p.c * p.h * p.l))))
    suffices hh : HasSign .unknown (((p.a * p.e) + (-1 * p.c * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .positive (((1 + (p.f * p.h) + (p.g * p.h * p.l)) + 0))
    suffices hh : HasSign .positive ((1 + (p.f * p.h) + (p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.f * p.h) + (p.g * p.h * p.l)) : ℝ)
    positivity

private def numeratorSigns31_5 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.zero,.zero,.negative]

private theorem numeratorCorrect31_5 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns31_5 j) ((certificate31_5 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.a * p.d * p.g * p.h * p.l) + (-1 * p.a * p.e * p.f * p.i * p.j) + (-1 * p.b * p.g * p.h * p.j * p.l) + (-1 * p.a * p.e * p.g * p.i * p.j * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.a * p.d * p.g * p.h * p.l) + (-1 * p.a * p.e * p.f * p.i * p.j) + (-1 * p.b * p.g * p.h * p.j * p.l) + (-1 * p.a * p.e * p.g * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.a * p.d * p.g * p.h * p.l) + (-1 * p.a * p.e * p.f * p.i * p.j) + (-1 * p.b * p.g * p.h * p.j * p.l) + (-1 * p.a * p.e * p.g * p.i * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.a * p.d * p.f * p.h) + (p.a * p.e * p.g * p.k) + (p.b * p.f * p.h * p.j) + (p.c * p.f * p.h * p.k) + (p.c * p.i * p.j * p.l) + (p.a * p.d * p.g * p.h * p.l) + (p.a * p.e * p.f * p.i * p.j) + (p.b * p.g * p.h * p.j * p.l) + (p.a * p.e * p.g * p.i * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def certificate32_0 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 32) 0 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,(-1 * p.d)]
  numerator := ![(-1 + (-1 * p.a * p.d)),(p.b * p.d),(-1 * p.c * p.d),0,p.e,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns32_0 : Fin 6 → CoefficientSign := ![.positive,.zero,.zero,.zero,.zero,.negative]

private theorem rateCorrect32_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns32_0 j) ((certificate32_0 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.d)))
    suffices hh : HasSign .negative ((-1 * p.d)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.d) : ℝ) < 0
    have hp : 0 < (p.d : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns32_0 : Fin 6 → CoefficientSign := ![.negative,.positive,.negative,.zero,.positive,.zero]

private theorem numeratorCorrect32_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns32_0 j) ((certificate32_0 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((-1 + (-1 * p.a * p.d)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((p.b * p.d))
    suffices hh : HasSign .positive ((p.b * p.d)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.b * p.d) : ℝ)
    positivity
  · change HasSign .negative ((-1 * p.c * p.d))
    suffices hh : HasSign .negative ((-1 * p.c * p.d)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.c * p.d) : ℝ) < 0
    have hp : 0 < ((p.c * p.d) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.e)
    suffices hh : HasSign .positive (p.e) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.e : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate32_1 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 32) 1 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,p.j]
  numerator := ![(p.a * p.j),(-1 + (-1 * p.b * p.j)),(p.c * p.j),0,0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns32_1 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.zero,.zero,.positive]

private theorem rateCorrect32_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns32_1 j) ((certificate32_1 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.j))
    suffices hh : HasSign .positive (p.j) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.j : ℝ)
    positivity

private def numeratorSigns32_1 : Fin 6 → CoefficientSign := ![.positive,.negative,.positive,.zero,.zero,.zero]

private theorem numeratorCorrect32_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns32_1 j) ((certificate32_1 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((p.a * p.j))
    suffices hh : HasSign .positive ((p.a * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a * p.j) : ℝ)
    positivity
  · change HasSign .negative ((-1 + (-1 * p.b * p.j)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.b * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.b * p.j)) : ℝ) < 0
    have hp : 0 < ((1 + (p.b * p.j)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((p.c * p.j))
    suffices hh : HasSign .positive ((p.c * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.c * p.j) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate32_2 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 32) 2 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,(-1 * p.k)]
  numerator := ![(-1 * p.a * p.k),(p.b * p.k),(-1 + (-1 * p.c * p.k)),(-1 * p.l),0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns32_2 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.zero,.zero,.negative]

private theorem rateCorrect32_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns32_2 j) ((certificate32_2 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.k)))
    suffices hh : HasSign .negative ((-1 * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.k) : ℝ) < 0
    have hp : 0 < (p.k : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns32_2 : Fin 6 → CoefficientSign := ![.negative,.positive,.negative,.negative,.zero,.zero]

private theorem numeratorCorrect32_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns32_2 j) ((certificate32_2 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((-1 * p.a * p.k))
    suffices hh : HasSign .negative ((-1 * p.a * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.a * p.k) : ℝ) < 0
    have hp : 0 < ((p.a * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((p.b * p.k))
    suffices hh : HasSign .positive ((p.b * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.b * p.k) : ℝ)
    positivity
  · change HasSign .negative ((-1 + (-1 * p.c * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.c * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.c * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((-1 * p.l))
    suffices hh : HasSign .negative ((-1 * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.l) : ℝ) < 0
    have hp : 0 < (p.l : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate32_3 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 32) 3 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,p.i,0,-1,p.h,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns32_3 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.positive,.zero,.zero]

private theorem rateCorrect32_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns32_3 j) ((certificate32_3 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns32_3 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.negative,.positive,.zero]

private theorem numeratorCorrect32_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns32_3 j) ((certificate32_3 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.i)
    suffices hh : HasSign .positive (p.i) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.i : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .positive (p.h)
    suffices hh : HasSign .positive (p.h) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.h : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate32_4 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 32) 4 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,0,p.g,(-1 * p.f),-1,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns32_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.zero,.positive,.zero]

private theorem rateCorrect32_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns32_4 j) ((certificate32_4 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns32_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.negative,.negative,.zero]

private theorem numeratorCorrect32_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns32_4 j) ((certificate32_4 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.g)
    suffices hh : HasSign .positive (p.g) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.g : ℝ)
    positivity
  · change HasSign .negative ((-1 * p.f))
    suffices hh : HasSign .negative ((-1 * p.f)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.f) : ℝ) < 0
    have hp : 0 < (p.f : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative (-1)
    suffices hh : HasSign .negative (-1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (-1 : ℝ) < 0
    have hp : 0 < (1 : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1 <;> ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate33_1 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 33) 1 where
  scale := (1 + (p.a * p.d))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![(p.a * p.j),0,0,0,0,p.j]
  numerator := ![0,(-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j)),(p.c * p.j),0,(p.a * p.e * p.j),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns33_1 : Fin 6 → CoefficientSign := ![.positive,.positive,.zero,.zero,.zero,.positive]

private theorem rateCorrect33_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns33_1 j) ((certificate33_1 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((0 + (p.a * p.j)))
    suffices hh : HasSign .positive ((p.a * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a * p.j) : ℝ)
    positivity
  · change HasSign .positive (((1 + (p.a * p.d)) + 0))
    suffices hh : HasSign .positive ((1 + (p.a * p.d))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.a * p.d)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.j))
    suffices hh : HasSign .positive (p.j) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.j : ℝ)
    positivity

private def numeratorSigns33_1 : Fin 6 → CoefficientSign := ![.zero,.negative,.positive,.zero,.positive,.zero]

private theorem numeratorCorrect33_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns33_1 j) ((certificate33_1 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.b * p.j)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((p.c * p.j))
    suffices hh : HasSign .positive ((p.c * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.c * p.j) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.a * p.e * p.j))
    suffices hh : HasSign .positive ((p.a * p.e * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a * p.e * p.j) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate33_2 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 33) 2 where
  scale := (1 + (p.a * p.d))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![(-1 * p.a * p.k),0,0,0,0,(-1 * p.k)]
  numerator := ![0,(p.b * p.k),(-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k)),((-1 * p.l) + (-1 * p.a * p.d * p.l)),(-1 * p.a * p.e * p.k),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns33_2 : Fin 6 → CoefficientSign := ![.negative,.zero,.positive,.zero,.zero,.negative]

private theorem rateCorrect33_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns33_2 j) ((certificate33_2 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((0 + (-1 * p.a * p.k)))
    suffices hh : HasSign .negative ((-1 * p.a * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.a * p.k) : ℝ) < 0
    have hp : 0 < ((p.a * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (((1 + (p.a * p.d)) + 0))
    suffices hh : HasSign .positive ((1 + (p.a * p.d))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.a * p.d)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.k)))
    suffices hh : HasSign .negative ((-1 * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.k) : ℝ) < 0
    have hp : 0 < (p.k : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns33_2 : Fin 6 → CoefficientSign := ![.zero,.positive,.negative,.negative,.negative,.zero]

private theorem numeratorCorrect33_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns33_2 j) ((certificate33_2 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.b * p.k))
    suffices hh : HasSign .positive ((p.b * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.b * p.k) : ℝ)
    positivity
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.c * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative (((-1 * p.l) + (-1 * p.a * p.d * p.l)))
    suffices hh : HasSign .negative (((-1 * p.l) + (-1 * p.a * p.d * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.l) + (-1 * p.a * p.d * p.l)) : ℝ) < 0
    have hp : 0 < ((p.l + (p.a * p.d * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((-1 * p.a * p.e * p.k))
    suffices hh : HasSign .negative ((-1 * p.a * p.e * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.a * p.e * p.k) : ℝ) < 0
    have hp : 0 < ((p.a * p.e * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate33_3 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 33) 3 where
  scale := (1 + (p.a * p.d))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,(p.i + (p.a * p.d * p.i)),0,(-1 + (-1 * p.a * p.d)),(p.h + (p.a * p.d * p.h)),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns33_3 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.positive,.zero,.zero]

private theorem rateCorrect33_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns33_3 j) ((certificate33_3 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (((1 + (p.a * p.d)) + 0))
    suffices hh : HasSign .positive ((1 + (p.a * p.d))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.a * p.d)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns33_3 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.negative,.positive,.zero]

private theorem numeratorCorrect33_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns33_3 j) ((certificate33_3 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.i + (p.a * p.d * p.i)))
    suffices hh : HasSign .positive ((p.i + (p.a * p.d * p.i))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.i + (p.a * p.d * p.i)) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.a * p.d)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((p.h + (p.a * p.d * p.h)))
    suffices hh : HasSign .positive ((p.h + (p.a * p.d * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.h + (p.a * p.d * p.h)) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate33_4 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 33) 4 where
  scale := (1 + (p.a * p.d))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,0,(p.g + (p.a * p.d * p.g)),((-1 * p.f) + (-1 * p.a * p.d * p.f)),(-1 + (-1 * p.a * p.d)),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns33_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.zero,.positive,.zero]

private theorem rateCorrect33_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns33_4 j) ((certificate33_4 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (((1 + (p.a * p.d)) + 0))
    suffices hh : HasSign .positive ((1 + (p.a * p.d))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.a * p.d)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns33_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.negative,.negative,.zero]

private theorem numeratorCorrect33_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns33_4 j) ((certificate33_4 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.g + (p.a * p.d * p.g)))
    suffices hh : HasSign .positive ((p.g + (p.a * p.d * p.g))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.g + (p.a * p.d * p.g)) : ℝ)
    positivity
  · change HasSign .negative (((-1 * p.f) + (-1 * p.a * p.d * p.f)))
    suffices hh : HasSign .negative (((-1 * p.f) + (-1 * p.a * p.d * p.f))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.f) + (-1 * p.a * p.d * p.f)) : ℝ) < 0
    have hp : 0 < ((p.f + (p.a * p.d * p.f)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((-1 + (-1 * p.a * p.d)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate34_0 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 34) 0 where
  scale := (1 + (p.b * p.j))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,(p.b * p.d),0,0,0,(-1 * p.d)]
  numerator := ![(-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j)),0,(-1 * p.c * p.d),0,(p.e + (p.b * p.e * p.j)),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns34_0 : Fin 6 → CoefficientSign := ![.positive,.positive,.zero,.zero,.zero,.negative]

private theorem rateCorrect34_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns34_0 j) ((certificate34_0 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive (((1 + (p.b * p.j)) + 0))
    suffices hh : HasSign .positive ((1 + (p.b * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.b * p.j)) : ℝ)
    positivity
  · change HasSign .positive ((0 + (p.b * p.d)))
    suffices hh : HasSign .positive ((p.b * p.d)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.b * p.d) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.d)))
    suffices hh : HasSign .negative ((-1 * p.d)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.d) : ℝ) < 0
    have hp : 0 < (p.d : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns34_0 : Fin 6 → CoefficientSign := ![.negative,.zero,.negative,.zero,.positive,.zero]

private theorem numeratorCorrect34_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns34_0 j) ((certificate34_0 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.b * p.j)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.c * p.d))
    suffices hh : HasSign .negative ((-1 * p.c * p.d)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.c * p.d) : ℝ) < 0
    have hp : 0 < ((p.c * p.d) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.e + (p.b * p.e * p.j)))
    suffices hh : HasSign .positive ((p.e + (p.b * p.e * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.e + (p.b * p.e * p.j)) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate34_2 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 34) 2 where
  scale := (1 + (p.b * p.j))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,(p.b * p.k),0,0,0,(-1 * p.k)]
  numerator := ![(-1 * p.a * p.k),0,(-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k)),((-1 * p.l) + (-1 * p.b * p.j * p.l)),0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns34_2 : Fin 6 → CoefficientSign := ![.zero,.positive,.positive,.zero,.zero,.negative]

private theorem rateCorrect34_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns34_2 j) ((certificate34_2 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + (p.b * p.k)))
    suffices hh : HasSign .positive ((p.b * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.b * p.k) : ℝ)
    positivity
  · change HasSign .positive (((1 + (p.b * p.j)) + 0))
    suffices hh : HasSign .positive ((1 + (p.b * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.b * p.j)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.k)))
    suffices hh : HasSign .negative ((-1 * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.k) : ℝ) < 0
    have hp : 0 < (p.k : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns34_2 : Fin 6 → CoefficientSign := ![.negative,.zero,.negative,.negative,.zero,.zero]

private theorem numeratorCorrect34_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns34_2 j) ((certificate34_2 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((-1 * p.a * p.k))
    suffices hh : HasSign .negative ((-1 * p.a * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.a * p.k) : ℝ) < 0
    have hp : 0 < ((p.a * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.b * p.j) + (p.c * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative (((-1 * p.l) + (-1 * p.b * p.j * p.l)))
    suffices hh : HasSign .negative (((-1 * p.l) + (-1 * p.b * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.l) + (-1 * p.b * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((p.l + (p.b * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate34_3 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 34) 3 where
  scale := (1 + (p.b * p.j))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,p.i,0,0,0,(p.i * p.j)]
  numerator := ![(p.a * p.i * p.j),0,(p.c * p.i * p.j),(-1 + (-1 * p.b * p.j)),(p.h + (p.b * p.h * p.j)),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns34_3 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.positive,.zero,.positive]

private theorem rateCorrect34_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns34_3 j) ((certificate34_3 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.i))
    suffices hh : HasSign .positive (p.i) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.i : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (((1 + (p.b * p.j)) + 0))
    suffices hh : HasSign .positive ((1 + (p.b * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.b * p.j)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + (p.i * p.j)))
    suffices hh : HasSign .positive ((p.i * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.i * p.j) : ℝ)
    positivity

private def numeratorSigns34_3 : Fin 6 → CoefficientSign := ![.positive,.zero,.positive,.negative,.positive,.zero]

private theorem numeratorCorrect34_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns34_3 j) ((certificate34_3 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((p.a * p.i * p.j))
    suffices hh : HasSign .positive ((p.a * p.i * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a * p.i * p.j) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.c * p.i * p.j))
    suffices hh : HasSign .positive ((p.c * p.i * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.c * p.i * p.j) : ℝ)
    positivity
  · change HasSign .negative ((-1 + (-1 * p.b * p.j)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.b * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.b * p.j)) : ℝ) < 0
    have hp : 0 < ((1 + (p.b * p.j)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((p.h + (p.b * p.h * p.j)))
    suffices hh : HasSign .positive ((p.h + (p.b * p.h * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.h + (p.b * p.h * p.j)) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate34_4 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 34) 4 where
  scale := (1 + (p.b * p.j))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,0,(p.g + (p.b * p.g * p.j)),((-1 * p.f) + (-1 * p.b * p.f * p.j)),(-1 + (-1 * p.b * p.j)),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns34_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.zero,.positive,.zero]

private theorem rateCorrect34_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns34_4 j) ((certificate34_4 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (((1 + (p.b * p.j)) + 0))
    suffices hh : HasSign .positive ((1 + (p.b * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.b * p.j)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns34_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.negative,.negative,.zero]

private theorem numeratorCorrect34_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns34_4 j) ((certificate34_4 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.g + (p.b * p.g * p.j)))
    suffices hh : HasSign .positive ((p.g + (p.b * p.g * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.g + (p.b * p.g * p.j)) : ℝ)
    positivity
  · change HasSign .negative (((-1 * p.f) + (-1 * p.b * p.f * p.j)))
    suffices hh : HasSign .negative (((-1 * p.f) + (-1 * p.b * p.f * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.f) + (-1 * p.b * p.f * p.j)) : ℝ) < 0
    have hp : 0 < ((p.f + (p.b * p.f * p.j)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((-1 + (-1 * p.b * p.j)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.b * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.b * p.j)) : ℝ) < 0
    have hp : 0 < ((1 + (p.b * p.j)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate35_2 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 35) 2 where
  scale := (1 + (p.a * p.d) + (p.b * p.j))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![(-1 * p.a * p.k),(p.b * p.k),0,0,0,(-1 * p.k)]
  numerator := ![0,0,(-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k)),((-1 * p.l) + (-1 * p.a * p.d * p.l) + (-1 * p.b * p.j * p.l)),(-1 * p.a * p.e * p.k),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns35_2 : Fin 6 → CoefficientSign := ![.negative,.positive,.positive,.zero,.zero,.negative]

private theorem rateCorrect35_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns35_2 j) ((certificate35_2 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((0 + (-1 * p.a * p.k)))
    suffices hh : HasSign .negative ((-1 * p.a * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.a * p.k) : ℝ) < 0
    have hp : 0 < ((p.a * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((0 + (p.b * p.k)))
    suffices hh : HasSign .positive ((p.b * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.b * p.k) : ℝ)
    positivity
  · change HasSign .positive (((1 + (p.a * p.d) + (p.b * p.j)) + 0))
    suffices hh : HasSign .positive ((1 + (p.a * p.d) + (p.b * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.a * p.d) + (p.b * p.j)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.k)))
    suffices hh : HasSign .negative ((-1 * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.k) : ℝ) < 0
    have hp : 0 < (p.k : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns35_2 : Fin 6 → CoefficientSign := ![.zero,.zero,.negative,.negative,.negative,.zero]

private theorem numeratorCorrect35_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns35_2 j) ((certificate35_2 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative (((-1 * p.l) + (-1 * p.a * p.d * p.l) + (-1 * p.b * p.j * p.l)))
    suffices hh : HasSign .negative (((-1 * p.l) + (-1 * p.a * p.d * p.l) + (-1 * p.b * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.l) + (-1 * p.a * p.d * p.l) + (-1 * p.b * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((p.l + (p.a * p.d * p.l) + (p.b * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((-1 * p.a * p.e * p.k))
    suffices hh : HasSign .negative ((-1 * p.a * p.e * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.a * p.e * p.k) : ℝ) < 0
    have hp : 0 < ((p.a * p.e * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate35_3 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 35) 3 where
  scale := (1 + (p.a * p.d) + (p.b * p.j))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![(p.a * p.i * p.j),(p.i + (p.a * p.d * p.i)),0,0,0,(p.i * p.j)]
  numerator := ![0,0,(p.c * p.i * p.j),(-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j)),(p.h + (p.a * p.d * p.h) + (p.b * p.h * p.j) + (p.a * p.e * p.i * p.j)),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns35_3 : Fin 6 → CoefficientSign := ![.positive,.positive,.zero,.positive,.zero,.positive]

private theorem rateCorrect35_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns35_3 j) ((certificate35_3 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((0 + (p.a * p.i * p.j)))
    suffices hh : HasSign .positive ((p.a * p.i * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a * p.i * p.j) : ℝ)
    positivity
  · change HasSign .positive ((0 + (p.i + (p.a * p.d * p.i))))
    suffices hh : HasSign .positive ((p.i + (p.a * p.d * p.i))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.i + (p.a * p.d * p.i)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (((1 + (p.a * p.d) + (p.b * p.j)) + 0))
    suffices hh : HasSign .positive ((1 + (p.a * p.d) + (p.b * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.a * p.d) + (p.b * p.j)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + (p.i * p.j)))
    suffices hh : HasSign .positive ((p.i * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.i * p.j) : ℝ)
    positivity

private def numeratorSigns35_3 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.negative,.positive,.zero]

private theorem numeratorCorrect35_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns35_3 j) ((certificate35_3 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.c * p.i * p.j))
    suffices hh : HasSign .positive ((p.c * p.i * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.c * p.i * p.j) : ℝ)
    positivity
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.b * p.j)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((p.h + (p.a * p.d * p.h) + (p.b * p.h * p.j) + (p.a * p.e * p.i * p.j)))
    suffices hh : HasSign .positive ((p.h + (p.a * p.d * p.h) + (p.b * p.h * p.j) + (p.a * p.e * p.i * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.h + (p.a * p.d * p.h) + (p.b * p.h * p.j) + (p.a * p.e * p.i * p.j)) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate35_4 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 35) 4 where
  scale := (1 + (p.a * p.d) + (p.b * p.j))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,0,(p.g + (p.a * p.d * p.g) + (p.b * p.g * p.j)),((-1 * p.f) + (-1 * p.a * p.d * p.f) + (-1 * p.b * p.f * p.j)),(-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j)),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns35_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.zero,.positive,.zero]

private theorem rateCorrect35_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns35_4 j) ((certificate35_4 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (((1 + (p.a * p.d) + (p.b * p.j)) + 0))
    suffices hh : HasSign .positive ((1 + (p.a * p.d) + (p.b * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.a * p.d) + (p.b * p.j)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns35_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.negative,.negative,.zero]

private theorem numeratorCorrect35_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns35_4 j) ((certificate35_4 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.g + (p.a * p.d * p.g) + (p.b * p.g * p.j)))
    suffices hh : HasSign .positive ((p.g + (p.a * p.d * p.g) + (p.b * p.g * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.g + (p.a * p.d * p.g) + (p.b * p.g * p.j)) : ℝ)
    positivity
  · change HasSign .negative (((-1 * p.f) + (-1 * p.a * p.d * p.f) + (-1 * p.b * p.f * p.j)))
    suffices hh : HasSign .negative (((-1 * p.f) + (-1 * p.a * p.d * p.f) + (-1 * p.b * p.f * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.f) + (-1 * p.a * p.d * p.f) + (-1 * p.b * p.f * p.j)) : ℝ) < 0
    have hp : 0 < ((p.f + (p.a * p.d * p.f) + (p.b * p.f * p.j)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.b * p.j)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate36_0 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 36) 0 where
  scale := (1 + (p.c * p.k))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,(-1 * p.c * p.d),0,0,(-1 * p.d)]
  numerator := ![(-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k)),(p.b * p.d),0,(p.c * p.d * p.l),(p.e + (p.c * p.e * p.k)),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns36_0 : Fin 6 → CoefficientSign := ![.positive,.zero,.negative,.zero,.zero,.negative]

private theorem rateCorrect36_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns36_0 j) ((certificate36_0 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive (((1 + (p.c * p.k)) + 0))
    suffices hh : HasSign .positive ((1 + (p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.c * p.k)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.c * p.d)))
    suffices hh : HasSign .negative ((-1 * p.c * p.d)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.c * p.d) : ℝ) < 0
    have hp : 0 < ((p.c * p.d) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.d)))
    suffices hh : HasSign .negative ((-1 * p.d)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.d) : ℝ) < 0
    have hp : 0 < (p.d : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns36_0 : Fin 6 → CoefficientSign := ![.negative,.positive,.zero,.positive,.positive,.zero]

private theorem numeratorCorrect36_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns36_0 j) ((certificate36_0 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.c * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((p.b * p.d))
    suffices hh : HasSign .positive ((p.b * p.d)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.b * p.d) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.c * p.d * p.l))
    suffices hh : HasSign .positive ((p.c * p.d * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.c * p.d * p.l) : ℝ)
    positivity
  · change HasSign .positive ((p.e + (p.c * p.e * p.k)))
    suffices hh : HasSign .positive ((p.e + (p.c * p.e * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.e + (p.c * p.e * p.k)) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate36_1 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 36) 1 where
  scale := (1 + (p.c * p.k))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,(p.c * p.j),0,0,p.j]
  numerator := ![(p.a * p.j),(-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k)),0,(-1 * p.c * p.j * p.l),0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns36_1 : Fin 6 → CoefficientSign := ![.zero,.positive,.positive,.zero,.zero,.positive]

private theorem rateCorrect36_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns36_1 j) ((certificate36_1 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (((1 + (p.c * p.k)) + 0))
    suffices hh : HasSign .positive ((1 + (p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.c * p.k)) : ℝ)
    positivity
  · change HasSign .positive ((0 + (p.c * p.j)))
    suffices hh : HasSign .positive ((p.c * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.c * p.j) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.j))
    suffices hh : HasSign .positive (p.j) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.j : ℝ)
    positivity

private def numeratorSigns36_1 : Fin 6 → CoefficientSign := ![.positive,.negative,.zero,.negative,.zero,.zero]

private theorem numeratorCorrect36_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns36_1 j) ((certificate36_1 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((p.a * p.j))
    suffices hh : HasSign .positive ((p.a * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a * p.j) : ℝ)
    positivity
  · change HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.b * p.j) + (p.c * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.c * p.j * p.l))
    suffices hh : HasSign .negative ((-1 * p.c * p.j * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.c * p.j * p.l) : ℝ) < 0
    have hp : 0 < ((p.c * p.j * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate36_3 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 36) 3 where
  scale := (1 + (p.c * p.k))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,(p.i + (p.c * p.i * p.k)),0,(-1 + (-1 * p.c * p.k)),(p.h + (p.c * p.h * p.k)),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns36_3 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.positive,.zero,.zero]

private theorem rateCorrect36_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns36_3 j) ((certificate36_3 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (((1 + (p.c * p.k)) + 0))
    suffices hh : HasSign .positive ((1 + (p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.c * p.k)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns36_3 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.negative,.positive,.zero]

private theorem numeratorCorrect36_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns36_3 j) ((certificate36_3 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.i + (p.c * p.i * p.k)))
    suffices hh : HasSign .positive ((p.i + (p.c * p.i * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.i + (p.c * p.i * p.k)) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.c * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.c * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.c * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((p.h + (p.c * p.h * p.k)))
    suffices hh : HasSign .positive ((p.h + (p.c * p.h * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.h + (p.c * p.h * p.k)) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate36_4 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 36) 4 where
  scale := (1 + (p.c * p.k))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,p.g,0,0,(-1 * p.g * p.k)]
  numerator := ![(-1 * p.a * p.g * p.k),(p.b * p.g * p.k),0,((-1 * p.f) + (-1 * p.g * p.l) + (-1 * p.c * p.f * p.k)),(-1 + (-1 * p.c * p.k)),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns36_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.zero,.positive,.negative]

private theorem rateCorrect36_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns36_4 j) ((certificate36_4 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.g))
    suffices hh : HasSign .positive (p.g) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.g : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (((1 + (p.c * p.k)) + 0))
    suffices hh : HasSign .positive ((1 + (p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.c * p.k)) : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.g * p.k)))
    suffices hh : HasSign .negative ((-1 * p.g * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.g * p.k) : ℝ) < 0
    have hp : 0 < ((p.g * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns36_4 : Fin 6 → CoefficientSign := ![.negative,.positive,.zero,.negative,.negative,.zero]

private theorem numeratorCorrect36_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns36_4 j) ((certificate36_4 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((-1 * p.a * p.g * p.k))
    suffices hh : HasSign .negative ((-1 * p.a * p.g * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.a * p.g * p.k) : ℝ) < 0
    have hp : 0 < ((p.a * p.g * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((p.b * p.g * p.k))
    suffices hh : HasSign .positive ((p.b * p.g * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.b * p.g * p.k) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (((-1 * p.f) + (-1 * p.g * p.l) + (-1 * p.c * p.f * p.k)))
    suffices hh : HasSign .negative (((-1 * p.f) + (-1 * p.g * p.l) + (-1 * p.c * p.f * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.f) + (-1 * p.g * p.l) + (-1 * p.c * p.f * p.k)) : ℝ) < 0
    have hp : 0 < ((p.f + (p.g * p.l) + (p.c * p.f * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((-1 + (-1 * p.c * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.c * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.c * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate37_1 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 37) 1 where
  scale := (1 + (p.a * p.d) + (p.c * p.k))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![(p.a * p.j),0,(p.c * p.j),0,0,p.j]
  numerator := ![0,(-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k)),0,(-1 * p.c * p.j * p.l),(p.a * p.e * p.j),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns37_1 : Fin 6 → CoefficientSign := ![.positive,.positive,.positive,.zero,.zero,.positive]

private theorem rateCorrect37_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns37_1 j) ((certificate37_1 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((0 + (p.a * p.j)))
    suffices hh : HasSign .positive ((p.a * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a * p.j) : ℝ)
    positivity
  · change HasSign .positive (((1 + (p.a * p.d) + (p.c * p.k)) + 0))
    suffices hh : HasSign .positive ((1 + (p.a * p.d) + (p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.a * p.d) + (p.c * p.k)) : ℝ)
    positivity
  · change HasSign .positive ((0 + (p.c * p.j)))
    suffices hh : HasSign .positive ((p.c * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.c * p.j) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.j))
    suffices hh : HasSign .positive (p.j) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.j : ℝ)
    positivity

private def numeratorSigns37_1 : Fin 6 → CoefficientSign := ![.zero,.negative,.zero,.negative,.positive,.zero]

private theorem numeratorCorrect37_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns37_1 j) ((certificate37_1 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.c * p.j * p.l))
    suffices hh : HasSign .negative ((-1 * p.c * p.j * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.c * p.j * p.l) : ℝ) < 0
    have hp : 0 < ((p.c * p.j * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((p.a * p.e * p.j))
    suffices hh : HasSign .positive ((p.a * p.e * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a * p.e * p.j) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate37_3 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 37) 3 where
  scale := (1 + (p.a * p.d) + (p.c * p.k))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,0]
  numerator := ![0,(p.i + (p.a * p.d * p.i) + (p.c * p.i * p.k)),0,(-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k)),(p.h + (p.a * p.d * p.h) + (p.c * p.h * p.k)),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns37_3 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.positive,.zero,.zero]

private theorem rateCorrect37_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns37_3 j) ((certificate37_3 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (((1 + (p.a * p.d) + (p.c * p.k)) + 0))
    suffices hh : HasSign .positive ((1 + (p.a * p.d) + (p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.a * p.d) + (p.c * p.k)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns37_3 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.negative,.positive,.zero]

private theorem numeratorCorrect37_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns37_3 j) ((certificate37_3 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.i + (p.a * p.d * p.i) + (p.c * p.i * p.k)))
    suffices hh : HasSign .positive ((p.i + (p.a * p.d * p.i) + (p.c * p.i * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.i + (p.a * p.d * p.i) + (p.c * p.i * p.k)) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.c * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((p.h + (p.a * p.d * p.h) + (p.c * p.h * p.k)))
    suffices hh : HasSign .positive ((p.h + (p.a * p.d * p.h) + (p.c * p.h * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.h + (p.a * p.d * p.h) + (p.c * p.h * p.k)) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate37_4 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 37) 4 where
  scale := (1 + (p.a * p.d) + (p.c * p.k))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![(-1 * p.a * p.g * p.k),0,(p.g + (p.a * p.d * p.g)),0,0,(-1 * p.g * p.k)]
  numerator := ![0,(p.b * p.g * p.k),0,((-1 * p.f) + (-1 * p.g * p.l) + (-1 * p.a * p.d * p.f) + (-1 * p.c * p.f * p.k) + (-1 * p.a * p.d * p.g * p.l)),(-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k) + (-1 * p.a * p.e * p.g * p.k)),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns37_4 : Fin 6 → CoefficientSign := ![.negative,.zero,.positive,.zero,.positive,.negative]

private theorem rateCorrect37_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns37_4 j) ((certificate37_4 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((0 + (-1 * p.a * p.g * p.k)))
    suffices hh : HasSign .negative ((-1 * p.a * p.g * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.a * p.g * p.k) : ℝ) < 0
    have hp : 0 < ((p.a * p.g * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + (p.g + (p.a * p.d * p.g))))
    suffices hh : HasSign .positive ((p.g + (p.a * p.d * p.g))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.g + (p.a * p.d * p.g)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (((1 + (p.a * p.d) + (p.c * p.k)) + 0))
    suffices hh : HasSign .positive ((1 + (p.a * p.d) + (p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.a * p.d) + (p.c * p.k)) : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.g * p.k)))
    suffices hh : HasSign .negative ((-1 * p.g * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.g * p.k) : ℝ) < 0
    have hp : 0 < ((p.g * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns37_4 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.negative,.negative,.zero]

private theorem numeratorCorrect37_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns37_4 j) ((certificate37_4 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.b * p.g * p.k))
    suffices hh : HasSign .positive ((p.b * p.g * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.b * p.g * p.k) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (((-1 * p.f) + (-1 * p.g * p.l) + (-1 * p.a * p.d * p.f) + (-1 * p.c * p.f * p.k) + (-1 * p.a * p.d * p.g * p.l)))
    suffices hh : HasSign .negative (((-1 * p.f) + (-1 * p.g * p.l) + (-1 * p.a * p.d * p.f) + (-1 * p.c * p.f * p.k) + (-1 * p.a * p.d * p.g * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.f) + (-1 * p.g * p.l) + (-1 * p.a * p.d * p.f) + (-1 * p.c * p.f * p.k) + (-1 * p.a * p.d * p.g * p.l)) : ℝ) < 0
    have hp : 0 < ((p.f + (p.g * p.l) + (p.a * p.d * p.f) + (p.c * p.f * p.k) + (p.a * p.d * p.g * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k) + (-1 * p.a * p.e * p.g * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k) + (-1 * p.a * p.e * p.g * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k) + (-1 * p.a * p.e * p.g * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.c * p.k) + (p.a * p.e * p.g * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate38_0 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 38) 0 where
  scale := (1 + (p.b * p.j) + (p.c * p.k))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,(p.b * p.d),(-1 * p.c * p.d),0,0,(-1 * p.d)]
  numerator := ![(-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k)),0,0,(p.c * p.d * p.l),(p.e + (p.b * p.e * p.j) + (p.c * p.e * p.k)),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns38_0 : Fin 6 → CoefficientSign := ![.positive,.positive,.negative,.zero,.zero,.negative]

private theorem rateCorrect38_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns38_0 j) ((certificate38_0 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive (((1 + (p.b * p.j) + (p.c * p.k)) + 0))
    suffices hh : HasSign .positive ((1 + (p.b * p.j) + (p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.b * p.j) + (p.c * p.k)) : ℝ)
    positivity
  · change HasSign .positive ((0 + (p.b * p.d)))
    suffices hh : HasSign .positive ((p.b * p.d)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.b * p.d) : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.c * p.d)))
    suffices hh : HasSign .negative ((-1 * p.c * p.d)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.c * p.d) : ℝ) < 0
    have hp : 0 < ((p.c * p.d) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.d)))
    suffices hh : HasSign .negative ((-1 * p.d)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.d) : ℝ) < 0
    have hp : 0 < (p.d : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns38_0 : Fin 6 → CoefficientSign := ![.negative,.zero,.zero,.positive,.positive,.zero]

private theorem numeratorCorrect38_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns38_0 j) ((certificate38_0 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.c * p.d * p.l))
    suffices hh : HasSign .positive ((p.c * p.d * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.c * p.d * p.l) : ℝ)
    positivity
  · change HasSign .positive ((p.e + (p.b * p.e * p.j) + (p.c * p.e * p.k)))
    suffices hh : HasSign .positive ((p.e + (p.b * p.e * p.j) + (p.c * p.e * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.e + (p.b * p.e * p.j) + (p.c * p.e * p.k)) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate38_3 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 38) 3 where
  scale := (1 + (p.b * p.j) + (p.c * p.k))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,(p.i + (p.c * p.i * p.k)),(p.c * p.i * p.j),0,0,(p.i * p.j)]
  numerator := ![(p.a * p.i * p.j),0,0,(-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.c * p.i * p.j * p.l)),(p.h + (p.b * p.h * p.j) + (p.c * p.h * p.k)),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns38_3 : Fin 6 → CoefficientSign := ![.zero,.positive,.positive,.positive,.zero,.positive]

private theorem rateCorrect38_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns38_3 j) ((certificate38_3 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + (p.i + (p.c * p.i * p.k))))
    suffices hh : HasSign .positive ((p.i + (p.c * p.i * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.i + (p.c * p.i * p.k)) : ℝ)
    positivity
  · change HasSign .positive ((0 + (p.c * p.i * p.j)))
    suffices hh : HasSign .positive ((p.c * p.i * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.c * p.i * p.j) : ℝ)
    positivity
  · change HasSign .positive (((1 + (p.b * p.j) + (p.c * p.k)) + 0))
    suffices hh : HasSign .positive ((1 + (p.b * p.j) + (p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.b * p.j) + (p.c * p.k)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + (p.i * p.j)))
    suffices hh : HasSign .positive ((p.i * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.i * p.j) : ℝ)
    positivity

private def numeratorSigns38_3 : Fin 6 → CoefficientSign := ![.positive,.zero,.zero,.negative,.positive,.zero]

private theorem numeratorCorrect38_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns38_3 j) ((certificate38_3 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((p.a * p.i * p.j))
    suffices hh : HasSign .positive ((p.a * p.i * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a * p.i * p.j) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.c * p.i * p.j * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.c * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.c * p.i * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.b * p.j) + (p.c * p.k) + (p.c * p.i * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((p.h + (p.b * p.h * p.j) + (p.c * p.h * p.k)))
    suffices hh : HasSign .positive ((p.h + (p.b * p.h * p.j) + (p.c * p.h * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.h + (p.b * p.h * p.j) + (p.c * p.h * p.k)) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate38_4 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 38) 4 where
  scale := (1 + (p.b * p.j) + (p.c * p.k))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,(p.b * p.g * p.k),(p.g + (p.b * p.g * p.j)),0,0,(-1 * p.g * p.k)]
  numerator := ![(-1 * p.a * p.g * p.k),0,0,((-1 * p.f) + (-1 * p.g * p.l) + (-1 * p.b * p.f * p.j) + (-1 * p.c * p.f * p.k) + (-1 * p.b * p.g * p.j * p.l)),(-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k)),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns38_4 : Fin 6 → CoefficientSign := ![.zero,.positive,.positive,.zero,.positive,.negative]

private theorem rateCorrect38_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns38_4 j) ((certificate38_4 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + (p.b * p.g * p.k)))
    suffices hh : HasSign .positive ((p.b * p.g * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.b * p.g * p.k) : ℝ)
    positivity
  · change HasSign .positive ((0 + (p.g + (p.b * p.g * p.j))))
    suffices hh : HasSign .positive ((p.g + (p.b * p.g * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.g + (p.b * p.g * p.j)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (((1 + (p.b * p.j) + (p.c * p.k)) + 0))
    suffices hh : HasSign .positive ((1 + (p.b * p.j) + (p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.b * p.j) + (p.c * p.k)) : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.g * p.k)))
    suffices hh : HasSign .negative ((-1 * p.g * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.g * p.k) : ℝ) < 0
    have hp : 0 < ((p.g * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns38_4 : Fin 6 → CoefficientSign := ![.negative,.zero,.zero,.negative,.negative,.zero]

private theorem numeratorCorrect38_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns38_4 j) ((certificate38_4 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((-1 * p.a * p.g * p.k))
    suffices hh : HasSign .negative ((-1 * p.a * p.g * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.a * p.g * p.k) : ℝ) < 0
    have hp : 0 < ((p.a * p.g * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (((-1 * p.f) + (-1 * p.g * p.l) + (-1 * p.b * p.f * p.j) + (-1 * p.c * p.f * p.k) + (-1 * p.b * p.g * p.j * p.l)))
    suffices hh : HasSign .negative (((-1 * p.f) + (-1 * p.g * p.l) + (-1 * p.b * p.f * p.j) + (-1 * p.c * p.f * p.k) + (-1 * p.b * p.g * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.f) + (-1 * p.g * p.l) + (-1 * p.b * p.f * p.j) + (-1 * p.c * p.f * p.k) + (-1 * p.b * p.g * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((p.f + (p.g * p.l) + (p.b * p.f * p.j) + (p.c * p.f * p.k) + (p.b * p.g * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.b * p.j) + (p.c * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate39_3 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 39) 3 where
  scale := (1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![(p.a * p.i * p.j),(p.i + (p.a * p.d * p.i) + (p.c * p.i * p.k)),(p.c * p.i * p.j),0,0,(p.i * p.j)]
  numerator := ![0,0,0,(-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.c * p.i * p.j * p.l)),(p.h + (p.a * p.d * p.h) + (p.b * p.h * p.j) + (p.c * p.h * p.k) + (p.a * p.e * p.i * p.j)),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns39_3 : Fin 6 → CoefficientSign := ![.positive,.positive,.positive,.positive,.zero,.positive]

private theorem rateCorrect39_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns39_3 j) ((certificate39_3 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((0 + (p.a * p.i * p.j)))
    suffices hh : HasSign .positive ((p.a * p.i * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a * p.i * p.j) : ℝ)
    positivity
  · change HasSign .positive ((0 + (p.i + (p.a * p.d * p.i) + (p.c * p.i * p.k))))
    suffices hh : HasSign .positive ((p.i + (p.a * p.d * p.i) + (p.c * p.i * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.i + (p.a * p.d * p.i) + (p.c * p.i * p.k)) : ℝ)
    positivity
  · change HasSign .positive ((0 + (p.c * p.i * p.j)))
    suffices hh : HasSign .positive ((p.c * p.i * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.c * p.i * p.j) : ℝ)
    positivity
  · change HasSign .positive (((1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k)) + 0))
    suffices hh : HasSign .positive ((1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + (p.i * p.j)))
    suffices hh : HasSign .positive ((p.i * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.i * p.j) : ℝ)
    positivity

private def numeratorSigns39_3 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.negative,.positive,.zero]

private theorem numeratorCorrect39_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns39_3 j) ((certificate39_3 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.c * p.i * p.j * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.c * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.c * p.i * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k) + (p.c * p.i * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((p.h + (p.a * p.d * p.h) + (p.b * p.h * p.j) + (p.c * p.h * p.k) + (p.a * p.e * p.i * p.j)))
    suffices hh : HasSign .positive ((p.h + (p.a * p.d * p.h) + (p.b * p.h * p.j) + (p.c * p.h * p.k) + (p.a * p.e * p.i * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.h + (p.a * p.d * p.h) + (p.b * p.h * p.j) + (p.c * p.h * p.k) + (p.a * p.e * p.i * p.j)) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate39_4 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 39) 4 where
  scale := (1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![(-1 * p.a * p.g * p.k),(p.b * p.g * p.k),(p.g + (p.a * p.d * p.g) + (p.b * p.g * p.j)),0,0,(-1 * p.g * p.k)]
  numerator := ![0,0,0,((-1 * p.f) + (-1 * p.g * p.l) + (-1 * p.a * p.d * p.f) + (-1 * p.b * p.f * p.j) + (-1 * p.c * p.f * p.k) + (-1 * p.a * p.d * p.g * p.l) + (-1 * p.b * p.g * p.j * p.l)),(-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.a * p.e * p.g * p.k)),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns39_4 : Fin 6 → CoefficientSign := ![.negative,.positive,.positive,.zero,.positive,.negative]

private theorem rateCorrect39_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns39_4 j) ((certificate39_4 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((0 + (-1 * p.a * p.g * p.k)))
    suffices hh : HasSign .negative ((-1 * p.a * p.g * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.a * p.g * p.k) : ℝ) < 0
    have hp : 0 < ((p.a * p.g * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((0 + (p.b * p.g * p.k)))
    suffices hh : HasSign .positive ((p.b * p.g * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.b * p.g * p.k) : ℝ)
    positivity
  · change HasSign .positive ((0 + (p.g + (p.a * p.d * p.g) + (p.b * p.g * p.j))))
    suffices hh : HasSign .positive ((p.g + (p.a * p.d * p.g) + (p.b * p.g * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.g + (p.a * p.d * p.g) + (p.b * p.g * p.j)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (((1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k)) + 0))
    suffices hh : HasSign .positive ((1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k)) : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.g * p.k)))
    suffices hh : HasSign .negative ((-1 * p.g * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.g * p.k) : ℝ) < 0
    have hp : 0 < ((p.g * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns39_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.negative,.negative,.zero]

private theorem numeratorCorrect39_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns39_4 j) ((certificate39_4 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (((-1 * p.f) + (-1 * p.g * p.l) + (-1 * p.a * p.d * p.f) + (-1 * p.b * p.f * p.j) + (-1 * p.c * p.f * p.k) + (-1 * p.a * p.d * p.g * p.l) + (-1 * p.b * p.g * p.j * p.l)))
    suffices hh : HasSign .negative (((-1 * p.f) + (-1 * p.g * p.l) + (-1 * p.a * p.d * p.f) + (-1 * p.b * p.f * p.j) + (-1 * p.c * p.f * p.k) + (-1 * p.a * p.d * p.g * p.l) + (-1 * p.b * p.g * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.f) + (-1 * p.g * p.l) + (-1 * p.a * p.d * p.f) + (-1 * p.b * p.f * p.j) + (-1 * p.c * p.f * p.k) + (-1 * p.a * p.d * p.g * p.l) + (-1 * p.b * p.g * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((p.f + (p.g * p.l) + (p.a * p.d * p.f) + (p.b * p.f * p.j) + (p.c * p.f * p.k) + (p.a * p.d * p.g * p.l) + (p.b * p.g * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.a * p.e * p.g * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.a * p.e * p.g * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.a * p.e * p.g * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k) + (p.a * p.e * p.g * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate40_0 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 40) 0 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,(-1 * p.d)]
  numerator := ![(-1 + (-1 * p.a * p.d)),(p.b * p.d),(-1 * p.c * p.d),0,p.e,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns40_0 : Fin 6 → CoefficientSign := ![.positive,.zero,.zero,.zero,.zero,.negative]

private theorem rateCorrect40_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns40_0 j) ((certificate40_0 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.d)))
    suffices hh : HasSign .negative ((-1 * p.d)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.d) : ℝ) < 0
    have hp : 0 < (p.d : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns40_0 : Fin 6 → CoefficientSign := ![.negative,.positive,.negative,.zero,.positive,.zero]

private theorem numeratorCorrect40_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns40_0 j) ((certificate40_0 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((-1 + (-1 * p.a * p.d)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((p.b * p.d))
    suffices hh : HasSign .positive ((p.b * p.d)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.b * p.d) : ℝ)
    positivity
  · change HasSign .negative ((-1 * p.c * p.d))
    suffices hh : HasSign .negative ((-1 * p.c * p.d)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.c * p.d) : ℝ) < 0
    have hp : 0 < ((p.c * p.d) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.e)
    suffices hh : HasSign .positive (p.e) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.e : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate40_1 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 40) 1 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,p.j]
  numerator := ![(p.a * p.j),(-1 + (-1 * p.b * p.j)),(p.c * p.j),0,0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns40_1 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.zero,.zero,.positive]

private theorem rateCorrect40_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns40_1 j) ((certificate40_1 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.j))
    suffices hh : HasSign .positive (p.j) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.j : ℝ)
    positivity

private def numeratorSigns40_1 : Fin 6 → CoefficientSign := ![.positive,.negative,.positive,.zero,.zero,.zero]

private theorem numeratorCorrect40_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns40_1 j) ((certificate40_1 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((p.a * p.j))
    suffices hh : HasSign .positive ((p.a * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a * p.j) : ℝ)
    positivity
  · change HasSign .negative ((-1 + (-1 * p.b * p.j)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.b * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.b * p.j)) : ℝ) < 0
    have hp : 0 < ((1 + (p.b * p.j)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((p.c * p.j))
    suffices hh : HasSign .positive ((p.c * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.c * p.j) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate40_2 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 40) 2 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,(-1 * p.l),0,(-1 * p.k)]
  numerator := ![(-1 * p.a * p.k),((p.b * p.k) + (-1 * p.i * p.l)),(-1 + (-1 * p.c * p.k)),0,(-1 * p.h * p.l),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns40_2 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.negative,.zero,.negative]

private theorem rateCorrect40_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns40_2 j) ((certificate40_2 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.l)))
    suffices hh : HasSign .negative ((-1 * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.l) : ℝ) < 0
    have hp : 0 < (p.l : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.k)))
    suffices hh : HasSign .negative ((-1 * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.k) : ℝ) < 0
    have hp : 0 < (p.k : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns40_2 : Fin 6 → CoefficientSign := ![.negative,.unknown,.negative,.zero,.negative,.zero]

private theorem numeratorCorrect40_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns40_2 j) ((certificate40_2 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((-1 * p.a * p.k))
    suffices hh : HasSign .negative ((-1 * p.a * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.a * p.k) : ℝ) < 0
    have hp : 0 < ((p.a * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .unknown (((p.b * p.k) + (-1 * p.i * p.l)))
    suffices hh : HasSign .unknown (((p.b * p.k) + (-1 * p.i * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .negative ((-1 + (-1 * p.c * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.c * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.c * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.h * p.l))
    suffices hh : HasSign .negative ((-1 * p.h * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.h * p.l) : ℝ) < 0
    have hp : 0 < ((p.h * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate40_4 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 40) 4 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,(-1 * p.f),0,0]
  numerator := ![0,(-1 * p.f * p.i),p.g,0,(-1 + (-1 * p.f * p.h)),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns40_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.negative,.positive,.zero]

private theorem rateCorrect40_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns40_4 j) ((certificate40_4 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.f)))
    suffices hh : HasSign .negative ((-1 * p.f)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.f) : ℝ) < 0
    have hp : 0 < (p.f : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns40_4 : Fin 6 → CoefficientSign := ![.zero,.negative,.positive,.zero,.negative,.zero]

private theorem numeratorCorrect40_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns40_4 j) ((certificate40_4 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.f * p.i))
    suffices hh : HasSign .negative ((-1 * p.f * p.i)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.f * p.i) : ℝ) < 0
    have hp : 0 < ((p.f * p.i) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive (p.g)
    suffices hh : HasSign .positive (p.g) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.g : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.f * p.h)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.f * p.h)) : ℝ) < 0
    have hp : 0 < ((1 + (p.f * p.h)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate41_1 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 41) 1 where
  scale := (1 + (p.a * p.d))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![(p.a * p.j),0,0,0,0,p.j]
  numerator := ![0,(-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j)),(p.c * p.j),0,(p.a * p.e * p.j),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns41_1 : Fin 6 → CoefficientSign := ![.positive,.positive,.zero,.zero,.zero,.positive]

private theorem rateCorrect41_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns41_1 j) ((certificate41_1 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((0 + (p.a * p.j)))
    suffices hh : HasSign .positive ((p.a * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a * p.j) : ℝ)
    positivity
  · change HasSign .positive (((1 + (p.a * p.d)) + 0))
    suffices hh : HasSign .positive ((1 + (p.a * p.d))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.a * p.d)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.j))
    suffices hh : HasSign .positive (p.j) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.j : ℝ)
    positivity

private def numeratorSigns41_1 : Fin 6 → CoefficientSign := ![.zero,.negative,.positive,.zero,.positive,.zero]

private theorem numeratorCorrect41_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns41_1 j) ((certificate41_1 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.b * p.j)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((p.c * p.j))
    suffices hh : HasSign .positive ((p.c * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.c * p.j) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.a * p.e * p.j))
    suffices hh : HasSign .positive ((p.a * p.e * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a * p.e * p.j) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate41_2 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 41) 2 where
  scale := (1 + (p.a * p.d))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![(-1 * p.a * p.k),0,0,((-1 * p.l) + (-1 * p.a * p.d * p.l)),0,(-1 * p.k)]
  numerator := ![0,((p.b * p.k) + (-1 * p.i * p.l) + (-1 * p.a * p.d * p.i * p.l)),(-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k)),0,((-1 * p.h * p.l) + (-1 * p.a * p.e * p.k) + (-1 * p.a * p.d * p.h * p.l)),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns41_2 : Fin 6 → CoefficientSign := ![.negative,.zero,.positive,.negative,.zero,.negative]

private theorem rateCorrect41_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns41_2 j) ((certificate41_2 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((0 + (-1 * p.a * p.k)))
    suffices hh : HasSign .negative ((-1 * p.a * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.a * p.k) : ℝ) < 0
    have hp : 0 < ((p.a * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (((1 + (p.a * p.d)) + 0))
    suffices hh : HasSign .positive ((1 + (p.a * p.d))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.a * p.d)) : ℝ)
    positivity
  · change HasSign .negative ((0 + ((-1 * p.l) + (-1 * p.a * p.d * p.l))))
    suffices hh : HasSign .negative (((-1 * p.l) + (-1 * p.a * p.d * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.l) + (-1 * p.a * p.d * p.l)) : ℝ) < 0
    have hp : 0 < ((p.l + (p.a * p.d * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.k)))
    suffices hh : HasSign .negative ((-1 * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.k) : ℝ) < 0
    have hp : 0 < (p.k : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns41_2 : Fin 6 → CoefficientSign := ![.zero,.unknown,.negative,.zero,.negative,.zero]

private theorem numeratorCorrect41_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns41_2 j) ((certificate41_2 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .unknown (((p.b * p.k) + (-1 * p.i * p.l) + (-1 * p.a * p.d * p.i * p.l)))
    suffices hh : HasSign .unknown (((p.b * p.k) + (-1 * p.i * p.l) + (-1 * p.a * p.d * p.i * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.c * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (((-1 * p.h * p.l) + (-1 * p.a * p.e * p.k) + (-1 * p.a * p.d * p.h * p.l)))
    suffices hh : HasSign .negative (((-1 * p.h * p.l) + (-1 * p.a * p.e * p.k) + (-1 * p.a * p.d * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.h * p.l) + (-1 * p.a * p.e * p.k) + (-1 * p.a * p.d * p.h * p.l)) : ℝ) < 0
    have hp : 0 < (((p.h * p.l) + (p.a * p.e * p.k) + (p.a * p.d * p.h * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate41_4 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 41) 4 where
  scale := (1 + (p.a * p.d))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,((-1 * p.f) + (-1 * p.a * p.d * p.f)),0,0]
  numerator := ![0,((-1 * p.f * p.i) + (-1 * p.a * p.d * p.f * p.i)),(p.g + (p.a * p.d * p.g)),0,(-1 + (-1 * p.a * p.d) + (-1 * p.f * p.h) + (-1 * p.a * p.d * p.f * p.h)),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns41_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.negative,.positive,.zero]

private theorem rateCorrect41_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns41_4 j) ((certificate41_4 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + ((-1 * p.f) + (-1 * p.a * p.d * p.f))))
    suffices hh : HasSign .negative (((-1 * p.f) + (-1 * p.a * p.d * p.f))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.f) + (-1 * p.a * p.d * p.f)) : ℝ) < 0
    have hp : 0 < ((p.f + (p.a * p.d * p.f)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive (((1 + (p.a * p.d)) + 0))
    suffices hh : HasSign .positive ((1 + (p.a * p.d))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.a * p.d)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns41_4 : Fin 6 → CoefficientSign := ![.zero,.negative,.positive,.zero,.negative,.zero]

private theorem numeratorCorrect41_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns41_4 j) ((certificate41_4 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (((-1 * p.f * p.i) + (-1 * p.a * p.d * p.f * p.i)))
    suffices hh : HasSign .negative (((-1 * p.f * p.i) + (-1 * p.a * p.d * p.f * p.i))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.f * p.i) + (-1 * p.a * p.d * p.f * p.i)) : ℝ) < 0
    have hp : 0 < (((p.f * p.i) + (p.a * p.d * p.f * p.i)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((p.g + (p.a * p.d * p.g)))
    suffices hh : HasSign .positive ((p.g + (p.a * p.d * p.g))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.g + (p.a * p.d * p.g)) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.f * p.h) + (-1 * p.a * p.d * p.f * p.h)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.f * p.h) + (-1 * p.a * p.d * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.f * p.h) + (-1 * p.a * p.d * p.f * p.h)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.f * p.h) + (p.a * p.d * p.f * p.h)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate42_0 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 42) 0 where
  scale := (1 + (p.b * p.j))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,(p.b * p.d),0,0,0,(-1 * p.d)]
  numerator := ![(-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j)),0,(-1 * p.c * p.d),0,(p.e + (p.b * p.e * p.j)),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns42_0 : Fin 6 → CoefficientSign := ![.positive,.positive,.zero,.zero,.zero,.negative]

private theorem rateCorrect42_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns42_0 j) ((certificate42_0 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive (((1 + (p.b * p.j)) + 0))
    suffices hh : HasSign .positive ((1 + (p.b * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.b * p.j)) : ℝ)
    positivity
  · change HasSign .positive ((0 + (p.b * p.d)))
    suffices hh : HasSign .positive ((p.b * p.d)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.b * p.d) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.d)))
    suffices hh : HasSign .negative ((-1 * p.d)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.d) : ℝ) < 0
    have hp : 0 < (p.d : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns42_0 : Fin 6 → CoefficientSign := ![.negative,.zero,.negative,.zero,.positive,.zero]

private theorem numeratorCorrect42_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns42_0 j) ((certificate42_0 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.b * p.j)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.c * p.d))
    suffices hh : HasSign .negative ((-1 * p.c * p.d)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.c * p.d) : ℝ) < 0
    have hp : 0 < ((p.c * p.d) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.e + (p.b * p.e * p.j)))
    suffices hh : HasSign .positive ((p.e + (p.b * p.e * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.e + (p.b * p.e * p.j)) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate42_2 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 42) 2 where
  scale := (1 + (p.b * p.j))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,((p.b * p.k) + (-1 * p.i * p.l)),0,((-1 * p.l) + (-1 * p.b * p.j * p.l)),0,((-1 * p.k) + (-1 * p.i * p.j * p.l))]
  numerator := ![((-1 * p.a * p.k) + (-1 * p.a * p.i * p.j * p.l)),0,(-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.c * p.i * p.j * p.l)),0,((-1 * p.h * p.l) + (-1 * p.b * p.h * p.j * p.l)),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns42_2 : Fin 6 → CoefficientSign := ![.zero,.unknown,.positive,.negative,.zero,.negative]

private theorem rateCorrect42_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns42_2 j) ((certificate42_2 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .unknown ((0 + ((p.b * p.k) + (-1 * p.i * p.l))))
    suffices hh : HasSign .unknown (((p.b * p.k) + (-1 * p.i * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .positive (((1 + (p.b * p.j)) + 0))
    suffices hh : HasSign .positive ((1 + (p.b * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.b * p.j)) : ℝ)
    positivity
  · change HasSign .negative ((0 + ((-1 * p.l) + (-1 * p.b * p.j * p.l))))
    suffices hh : HasSign .negative (((-1 * p.l) + (-1 * p.b * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.l) + (-1 * p.b * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((p.l + (p.b * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + ((-1 * p.k) + (-1 * p.i * p.j * p.l))))
    suffices hh : HasSign .negative (((-1 * p.k) + (-1 * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.k) + (-1 * p.i * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((p.k + (p.i * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns42_2 : Fin 6 → CoefficientSign := ![.negative,.zero,.negative,.zero,.negative,.zero]

private theorem numeratorCorrect42_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns42_2 j) ((certificate42_2 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative (((-1 * p.a * p.k) + (-1 * p.a * p.i * p.j * p.l)))
    suffices hh : HasSign .negative (((-1 * p.a * p.k) + (-1 * p.a * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.a * p.k) + (-1 * p.a * p.i * p.j * p.l)) : ℝ) < 0
    have hp : 0 < (((p.a * p.k) + (p.a * p.i * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.c * p.i * p.j * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.c * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.c * p.i * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.b * p.j) + (p.c * p.k) + (p.c * p.i * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (((-1 * p.h * p.l) + (-1 * p.b * p.h * p.j * p.l)))
    suffices hh : HasSign .negative (((-1 * p.h * p.l) + (-1 * p.b * p.h * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.h * p.l) + (-1 * p.b * p.h * p.j * p.l)) : ℝ) < 0
    have hp : 0 < (((p.h * p.l) + (p.b * p.h * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate42_4 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 42) 4 where
  scale := (1 + (p.b * p.j))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,(-1 * p.f * p.i),0,((-1 * p.f) + (-1 * p.b * p.f * p.j)),0,(-1 * p.f * p.i * p.j)]
  numerator := ![(-1 * p.a * p.f * p.i * p.j),0,(p.g + (p.b * p.g * p.j) + (-1 * p.c * p.f * p.i * p.j)),0,(-1 + (-1 * p.b * p.j) + (-1 * p.f * p.h) + (-1 * p.b * p.f * p.h * p.j)),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns42_4 : Fin 6 → CoefficientSign := ![.zero,.negative,.zero,.negative,.positive,.negative]

private theorem rateCorrect42_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns42_4 j) ((certificate42_4 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.f * p.i)))
    suffices hh : HasSign .negative ((-1 * p.f * p.i)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.f * p.i) : ℝ) < 0
    have hp : 0 < ((p.f * p.i) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + ((-1 * p.f) + (-1 * p.b * p.f * p.j))))
    suffices hh : HasSign .negative (((-1 * p.f) + (-1 * p.b * p.f * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.f) + (-1 * p.b * p.f * p.j)) : ℝ) < 0
    have hp : 0 < ((p.f + (p.b * p.f * p.j)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive (((1 + (p.b * p.j)) + 0))
    suffices hh : HasSign .positive ((1 + (p.b * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.b * p.j)) : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.f * p.i * p.j)))
    suffices hh : HasSign .negative ((-1 * p.f * p.i * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.f * p.i * p.j) : ℝ) < 0
    have hp : 0 < ((p.f * p.i * p.j) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns42_4 : Fin 6 → CoefficientSign := ![.negative,.zero,.unknown,.zero,.negative,.zero]

private theorem numeratorCorrect42_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns42_4 j) ((certificate42_4 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((-1 * p.a * p.f * p.i * p.j))
    suffices hh : HasSign .negative ((-1 * p.a * p.f * p.i * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.a * p.f * p.i * p.j) : ℝ) < 0
    have hp : 0 < ((p.a * p.f * p.i * p.j) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .unknown ((p.g + (p.b * p.g * p.j) + (-1 * p.c * p.f * p.i * p.j)))
    suffices hh : HasSign .unknown ((p.g + (p.b * p.g * p.j) + (-1 * p.c * p.f * p.i * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.f * p.h) + (-1 * p.b * p.f * p.h * p.j)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.f * p.h) + (-1 * p.b * p.f * p.h * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.b * p.j) + (-1 * p.f * p.h) + (-1 * p.b * p.f * p.h * p.j)) : ℝ) < 0
    have hp : 0 < ((1 + (p.b * p.j) + (p.f * p.h) + (p.b * p.f * p.h * p.j)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate43_2 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 43) 2 where
  scale := (1 + (p.a * p.d) + (p.b * p.j))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![((-1 * p.a * p.k) + (-1 * p.a * p.i * p.j * p.l)),((p.b * p.k) + (-1 * p.i * p.l) + (-1 * p.a * p.d * p.i * p.l)),0,((-1 * p.l) + (-1 * p.a * p.d * p.l) + (-1 * p.b * p.j * p.l)),0,((-1 * p.k) + (-1 * p.i * p.j * p.l))]
  numerator := ![0,0,(-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.c * p.i * p.j * p.l)),0,((-1 * p.h * p.l) + (-1 * p.a * p.e * p.k) + (-1 * p.a * p.d * p.h * p.l) + (-1 * p.b * p.h * p.j * p.l) + (-1 * p.a * p.e * p.i * p.j * p.l)),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns43_2 : Fin 6 → CoefficientSign := ![.negative,.unknown,.positive,.negative,.zero,.negative]

private theorem rateCorrect43_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns43_2 j) ((certificate43_2 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((0 + ((-1 * p.a * p.k) + (-1 * p.a * p.i * p.j * p.l))))
    suffices hh : HasSign .negative (((-1 * p.a * p.k) + (-1 * p.a * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.a * p.k) + (-1 * p.a * p.i * p.j * p.l)) : ℝ) < 0
    have hp : 0 < (((p.a * p.k) + (p.a * p.i * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .unknown ((0 + ((p.b * p.k) + (-1 * p.i * p.l) + (-1 * p.a * p.d * p.i * p.l))))
    suffices hh : HasSign .unknown (((p.b * p.k) + (-1 * p.i * p.l) + (-1 * p.a * p.d * p.i * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .positive (((1 + (p.a * p.d) + (p.b * p.j)) + 0))
    suffices hh : HasSign .positive ((1 + (p.a * p.d) + (p.b * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.a * p.d) + (p.b * p.j)) : ℝ)
    positivity
  · change HasSign .negative ((0 + ((-1 * p.l) + (-1 * p.a * p.d * p.l) + (-1 * p.b * p.j * p.l))))
    suffices hh : HasSign .negative (((-1 * p.l) + (-1 * p.a * p.d * p.l) + (-1 * p.b * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.l) + (-1 * p.a * p.d * p.l) + (-1 * p.b * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((p.l + (p.a * p.d * p.l) + (p.b * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + ((-1 * p.k) + (-1 * p.i * p.j * p.l))))
    suffices hh : HasSign .negative (((-1 * p.k) + (-1 * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.k) + (-1 * p.i * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((p.k + (p.i * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns43_2 : Fin 6 → CoefficientSign := ![.zero,.zero,.negative,.zero,.negative,.zero]

private theorem numeratorCorrect43_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns43_2 j) ((certificate43_2 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.c * p.i * p.j * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.c * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.c * p.i * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k) + (p.c * p.i * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (((-1 * p.h * p.l) + (-1 * p.a * p.e * p.k) + (-1 * p.a * p.d * p.h * p.l) + (-1 * p.b * p.h * p.j * p.l) + (-1 * p.a * p.e * p.i * p.j * p.l)))
    suffices hh : HasSign .negative (((-1 * p.h * p.l) + (-1 * p.a * p.e * p.k) + (-1 * p.a * p.d * p.h * p.l) + (-1 * p.b * p.h * p.j * p.l) + (-1 * p.a * p.e * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.h * p.l) + (-1 * p.a * p.e * p.k) + (-1 * p.a * p.d * p.h * p.l) + (-1 * p.b * p.h * p.j * p.l) + (-1 * p.a * p.e * p.i * p.j * p.l)) : ℝ) < 0
    have hp : 0 < (((p.h * p.l) + (p.a * p.e * p.k) + (p.a * p.d * p.h * p.l) + (p.b * p.h * p.j * p.l) + (p.a * p.e * p.i * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate43_4 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 43) 4 where
  scale := (1 + (p.a * p.d) + (p.b * p.j))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![(-1 * p.a * p.f * p.i * p.j),((-1 * p.f * p.i) + (-1 * p.a * p.d * p.f * p.i)),0,((-1 * p.f) + (-1 * p.a * p.d * p.f) + (-1 * p.b * p.f * p.j)),0,(-1 * p.f * p.i * p.j)]
  numerator := ![0,0,(p.g + (p.a * p.d * p.g) + (p.b * p.g * p.j) + (-1 * p.c * p.f * p.i * p.j)),0,(-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.f * p.h) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.a * p.e * p.f * p.i * p.j)),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns43_4 : Fin 6 → CoefficientSign := ![.negative,.negative,.zero,.negative,.positive,.negative]

private theorem rateCorrect43_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns43_4 j) ((certificate43_4 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((0 + (-1 * p.a * p.f * p.i * p.j)))
    suffices hh : HasSign .negative ((-1 * p.a * p.f * p.i * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.a * p.f * p.i * p.j) : ℝ) < 0
    have hp : 0 < ((p.a * p.f * p.i * p.j) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((0 + ((-1 * p.f * p.i) + (-1 * p.a * p.d * p.f * p.i))))
    suffices hh : HasSign .negative (((-1 * p.f * p.i) + (-1 * p.a * p.d * p.f * p.i))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.f * p.i) + (-1 * p.a * p.d * p.f * p.i)) : ℝ) < 0
    have hp : 0 < (((p.f * p.i) + (p.a * p.d * p.f * p.i)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + ((-1 * p.f) + (-1 * p.a * p.d * p.f) + (-1 * p.b * p.f * p.j))))
    suffices hh : HasSign .negative (((-1 * p.f) + (-1 * p.a * p.d * p.f) + (-1 * p.b * p.f * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.f) + (-1 * p.a * p.d * p.f) + (-1 * p.b * p.f * p.j)) : ℝ) < 0
    have hp : 0 < ((p.f + (p.a * p.d * p.f) + (p.b * p.f * p.j)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive (((1 + (p.a * p.d) + (p.b * p.j)) + 0))
    suffices hh : HasSign .positive ((1 + (p.a * p.d) + (p.b * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.a * p.d) + (p.b * p.j)) : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.f * p.i * p.j)))
    suffices hh : HasSign .negative ((-1 * p.f * p.i * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.f * p.i * p.j) : ℝ) < 0
    have hp : 0 < ((p.f * p.i * p.j) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns43_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.unknown,.zero,.negative,.zero]

private theorem numeratorCorrect43_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns43_4 j) ((certificate43_4 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .unknown ((p.g + (p.a * p.d * p.g) + (p.b * p.g * p.j) + (-1 * p.c * p.f * p.i * p.j)))
    suffices hh : HasSign .unknown ((p.g + (p.a * p.d * p.g) + (p.b * p.g * p.j) + (-1 * p.c * p.f * p.i * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.f * p.h) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.a * p.e * p.f * p.i * p.j)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.f * p.h) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.a * p.e * p.f * p.i * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.f * p.h) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.a * p.e * p.f * p.i * p.j)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.b * p.j) + (p.f * p.h) + (p.a * p.d * p.f * p.h) + (p.b * p.f * p.h * p.j) + (p.a * p.e * p.f * p.i * p.j)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate44_0 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 44) 0 where
  scale := (1 + (p.c * p.k))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,(-1 * p.c * p.d),(p.c * p.d * p.l),0,(-1 * p.d)]
  numerator := ![(-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k)),((p.b * p.d) + (p.c * p.d * p.i * p.l)),0,0,(p.e + (p.c * p.e * p.k) + (p.c * p.d * p.h * p.l)),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns44_0 : Fin 6 → CoefficientSign := ![.positive,.zero,.negative,.positive,.zero,.negative]

private theorem rateCorrect44_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns44_0 j) ((certificate44_0 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive (((1 + (p.c * p.k)) + 0))
    suffices hh : HasSign .positive ((1 + (p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.c * p.k)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.c * p.d)))
    suffices hh : HasSign .negative ((-1 * p.c * p.d)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.c * p.d) : ℝ) < 0
    have hp : 0 < ((p.c * p.d) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((0 + (p.c * p.d * p.l)))
    suffices hh : HasSign .positive ((p.c * p.d * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.c * p.d * p.l) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.d)))
    suffices hh : HasSign .negative ((-1 * p.d)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.d) : ℝ) < 0
    have hp : 0 < (p.d : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns44_0 : Fin 6 → CoefficientSign := ![.negative,.positive,.zero,.zero,.positive,.zero]

private theorem numeratorCorrect44_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns44_0 j) ((certificate44_0 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.c * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive (((p.b * p.d) + (p.c * p.d * p.i * p.l)))
    suffices hh : HasSign .positive (((p.b * p.d) + (p.c * p.d * p.i * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (((p.b * p.d) + (p.c * p.d * p.i * p.l)) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.e + (p.c * p.e * p.k) + (p.c * p.d * p.h * p.l)))
    suffices hh : HasSign .positive ((p.e + (p.c * p.e * p.k) + (p.c * p.d * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.e + (p.c * p.e * p.k) + (p.c * p.d * p.h * p.l)) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate44_1 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 44) 1 where
  scale := (1 + (p.c * p.k))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,(p.c * p.j),(-1 * p.c * p.j * p.l),0,p.j]
  numerator := ![(p.a * p.j),(-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.c * p.i * p.j * p.l)),0,0,(-1 * p.c * p.h * p.j * p.l),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns44_1 : Fin 6 → CoefficientSign := ![.zero,.positive,.positive,.negative,.zero,.positive]

private theorem rateCorrect44_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns44_1 j) ((certificate44_1 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (((1 + (p.c * p.k)) + 0))
    suffices hh : HasSign .positive ((1 + (p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.c * p.k)) : ℝ)
    positivity
  · change HasSign .positive ((0 + (p.c * p.j)))
    suffices hh : HasSign .positive ((p.c * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.c * p.j) : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.c * p.j * p.l)))
    suffices hh : HasSign .negative ((-1 * p.c * p.j * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.c * p.j * p.l) : ℝ) < 0
    have hp : 0 < ((p.c * p.j * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.j))
    suffices hh : HasSign .positive (p.j) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.j : ℝ)
    positivity

private def numeratorSigns44_1 : Fin 6 → CoefficientSign := ![.positive,.negative,.zero,.zero,.negative,.zero]

private theorem numeratorCorrect44_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns44_1 j) ((certificate44_1 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((p.a * p.j))
    suffices hh : HasSign .positive ((p.a * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a * p.j) : ℝ)
    positivity
  · change HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.c * p.i * p.j * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.c * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.c * p.i * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.b * p.j) + (p.c * p.k) + (p.c * p.i * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.c * p.h * p.j * p.l))
    suffices hh : HasSign .negative ((-1 * p.c * p.h * p.j * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.c * p.h * p.j * p.l) : ℝ) < 0
    have hp : 0 < ((p.c * p.h * p.j * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate44_4 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 44) 4 where
  scale := (1 + (p.c * p.k))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,p.g,((-1 * p.f) + (-1 * p.g * p.l) + (-1 * p.c * p.f * p.k)),0,(-1 * p.g * p.k)]
  numerator := ![(-1 * p.a * p.g * p.k),((-1 * p.f * p.i) + (p.b * p.g * p.k) + (-1 * p.g * p.i * p.l) + (-1 * p.c * p.f * p.i * p.k)),0,0,(-1 + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.c * p.f * p.h * p.k)),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns44_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.negative,.positive,.negative]

private theorem rateCorrect44_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns44_4 j) ((certificate44_4 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.g))
    suffices hh : HasSign .positive (p.g) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.g : ℝ)
    positivity
  · change HasSign .negative ((0 + ((-1 * p.f) + (-1 * p.g * p.l) + (-1 * p.c * p.f * p.k))))
    suffices hh : HasSign .negative (((-1 * p.f) + (-1 * p.g * p.l) + (-1 * p.c * p.f * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.f) + (-1 * p.g * p.l) + (-1 * p.c * p.f * p.k)) : ℝ) < 0
    have hp : 0 < ((p.f + (p.g * p.l) + (p.c * p.f * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive (((1 + (p.c * p.k)) + 0))
    suffices hh : HasSign .positive ((1 + (p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.c * p.k)) : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.g * p.k)))
    suffices hh : HasSign .negative ((-1 * p.g * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.g * p.k) : ℝ) < 0
    have hp : 0 < ((p.g * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns44_4 : Fin 6 → CoefficientSign := ![.negative,.unknown,.zero,.zero,.negative,.zero]

private theorem numeratorCorrect44_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns44_4 j) ((certificate44_4 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((-1 * p.a * p.g * p.k))
    suffices hh : HasSign .negative ((-1 * p.a * p.g * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.a * p.g * p.k) : ℝ) < 0
    have hp : 0 < ((p.a * p.g * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .unknown (((-1 * p.f * p.i) + (p.b * p.g * p.k) + (-1 * p.g * p.i * p.l) + (-1 * p.c * p.f * p.i * p.k)))
    suffices hh : HasSign .unknown (((-1 * p.f * p.i) + (p.b * p.g * p.k) + (-1 * p.g * p.i * p.l) + (-1 * p.c * p.f * p.i * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.c * p.f * p.h * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.c * p.f * p.h * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.c * p.f * p.h * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.c * p.f * p.h * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate45_1 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 45) 1 where
  scale := (1 + (p.a * p.d) + (p.c * p.k))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![(p.a * p.j),0,(p.c * p.j),(-1 * p.c * p.j * p.l),0,p.j]
  numerator := ![0,(-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.c * p.i * p.j * p.l)),0,0,((p.a * p.e * p.j) + (-1 * p.c * p.h * p.j * p.l)),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns45_1 : Fin 6 → CoefficientSign := ![.positive,.positive,.positive,.negative,.zero,.positive]

private theorem rateCorrect45_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns45_1 j) ((certificate45_1 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((0 + (p.a * p.j)))
    suffices hh : HasSign .positive ((p.a * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a * p.j) : ℝ)
    positivity
  · change HasSign .positive (((1 + (p.a * p.d) + (p.c * p.k)) + 0))
    suffices hh : HasSign .positive ((1 + (p.a * p.d) + (p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.a * p.d) + (p.c * p.k)) : ℝ)
    positivity
  · change HasSign .positive ((0 + (p.c * p.j)))
    suffices hh : HasSign .positive ((p.c * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.c * p.j) : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.c * p.j * p.l)))
    suffices hh : HasSign .negative ((-1 * p.c * p.j * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.c * p.j * p.l) : ℝ) < 0
    have hp : 0 < ((p.c * p.j * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.j))
    suffices hh : HasSign .positive (p.j) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.j : ℝ)
    positivity

private def numeratorSigns45_1 : Fin 6 → CoefficientSign := ![.zero,.negative,.zero,.zero,.unknown,.zero]

private theorem numeratorCorrect45_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns45_1 j) ((certificate45_1 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.c * p.i * p.j * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.c * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.c * p.i * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k) + (p.c * p.i * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .unknown (((p.a * p.e * p.j) + (-1 * p.c * p.h * p.j * p.l)))
    suffices hh : HasSign .unknown (((p.a * p.e * p.j) + (-1 * p.c * p.h * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate45_4 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 45) 4 where
  scale := (1 + (p.a * p.d) + (p.c * p.k))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![(-1 * p.a * p.g * p.k),0,(p.g + (p.a * p.d * p.g)),((-1 * p.f) + (-1 * p.g * p.l) + (-1 * p.a * p.d * p.f) + (-1 * p.c * p.f * p.k) + (-1 * p.a * p.d * p.g * p.l)),0,(-1 * p.g * p.k)]
  numerator := ![0,((-1 * p.f * p.i) + (p.b * p.g * p.k) + (-1 * p.g * p.i * p.l) + (-1 * p.a * p.d * p.f * p.i) + (-1 * p.c * p.f * p.i * p.k) + (-1 * p.a * p.d * p.g * p.i * p.l)),0,0,(-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.a * p.d * p.g * p.h * p.l)),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns45_4 : Fin 6 → CoefficientSign := ![.negative,.zero,.positive,.negative,.positive,.negative]

private theorem rateCorrect45_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns45_4 j) ((certificate45_4 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((0 + (-1 * p.a * p.g * p.k)))
    suffices hh : HasSign .negative ((-1 * p.a * p.g * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.a * p.g * p.k) : ℝ) < 0
    have hp : 0 < ((p.a * p.g * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + (p.g + (p.a * p.d * p.g))))
    suffices hh : HasSign .positive ((p.g + (p.a * p.d * p.g))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.g + (p.a * p.d * p.g)) : ℝ)
    positivity
  · change HasSign .negative ((0 + ((-1 * p.f) + (-1 * p.g * p.l) + (-1 * p.a * p.d * p.f) + (-1 * p.c * p.f * p.k) + (-1 * p.a * p.d * p.g * p.l))))
    suffices hh : HasSign .negative (((-1 * p.f) + (-1 * p.g * p.l) + (-1 * p.a * p.d * p.f) + (-1 * p.c * p.f * p.k) + (-1 * p.a * p.d * p.g * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.f) + (-1 * p.g * p.l) + (-1 * p.a * p.d * p.f) + (-1 * p.c * p.f * p.k) + (-1 * p.a * p.d * p.g * p.l)) : ℝ) < 0
    have hp : 0 < ((p.f + (p.g * p.l) + (p.a * p.d * p.f) + (p.c * p.f * p.k) + (p.a * p.d * p.g * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive (((1 + (p.a * p.d) + (p.c * p.k)) + 0))
    suffices hh : HasSign .positive ((1 + (p.a * p.d) + (p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.a * p.d) + (p.c * p.k)) : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.g * p.k)))
    suffices hh : HasSign .negative ((-1 * p.g * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.g * p.k) : ℝ) < 0
    have hp : 0 < ((p.g * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns45_4 : Fin 6 → CoefficientSign := ![.zero,.unknown,.zero,.zero,.negative,.zero]

private theorem numeratorCorrect45_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns45_4 j) ((certificate45_4 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .unknown (((-1 * p.f * p.i) + (p.b * p.g * p.k) + (-1 * p.g * p.i * p.l) + (-1 * p.a * p.d * p.f * p.i) + (-1 * p.c * p.f * p.i * p.k) + (-1 * p.a * p.d * p.g * p.i * p.l)))
    suffices hh : HasSign .unknown (((-1 * p.f * p.i) + (p.b * p.g * p.k) + (-1 * p.g * p.i * p.l) + (-1 * p.a * p.d * p.f * p.i) + (-1 * p.c * p.f * p.i * p.k) + (-1 * p.a * p.d * p.g * p.i * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.a * p.d * p.g * p.h * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.a * p.d * p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.a * p.d * p.g * p.h * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.a * p.d * p.f * p.h) + (p.a * p.e * p.g * p.k) + (p.c * p.f * p.h * p.k) + (p.a * p.d * p.g * p.h * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate46_0 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 46) 0 where
  scale := (1 + (p.b * p.j) + (p.c * p.k) + (p.c * p.i * p.j * p.l))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,((p.b * p.d) + (p.c * p.d * p.i * p.l)),(-1 * p.c * p.d),(p.c * p.d * p.l),0,(-1 * p.d)]
  numerator := ![(-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.c * p.i * p.j * p.l)),0,0,0,(p.e + (p.b * p.e * p.j) + (p.c * p.e * p.k) + (p.c * p.d * p.h * p.l) + (p.c * p.e * p.i * p.j * p.l)),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns46_0 : Fin 6 → CoefficientSign := ![.positive,.positive,.negative,.positive,.zero,.negative]

private theorem rateCorrect46_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns46_0 j) ((certificate46_0 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive (((1 + (p.b * p.j) + (p.c * p.k) + (p.c * p.i * p.j * p.l)) + 0))
    suffices hh : HasSign .positive ((1 + (p.b * p.j) + (p.c * p.k) + (p.c * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.b * p.j) + (p.c * p.k) + (p.c * p.i * p.j * p.l)) : ℝ)
    positivity
  · change HasSign .positive ((0 + ((p.b * p.d) + (p.c * p.d * p.i * p.l))))
    suffices hh : HasSign .positive (((p.b * p.d) + (p.c * p.d * p.i * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (((p.b * p.d) + (p.c * p.d * p.i * p.l)) : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.c * p.d)))
    suffices hh : HasSign .negative ((-1 * p.c * p.d)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.c * p.d) : ℝ) < 0
    have hp : 0 < ((p.c * p.d) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((0 + (p.c * p.d * p.l)))
    suffices hh : HasSign .positive ((p.c * p.d * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.c * p.d * p.l) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.d)))
    suffices hh : HasSign .negative ((-1 * p.d)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.d) : ℝ) < 0
    have hp : 0 < (p.d : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns46_0 : Fin 6 → CoefficientSign := ![.negative,.zero,.zero,.zero,.positive,.zero]

private theorem numeratorCorrect46_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns46_0 j) ((certificate46_0 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.c * p.i * p.j * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.c * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.c * p.i * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k) + (p.c * p.i * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.e + (p.b * p.e * p.j) + (p.c * p.e * p.k) + (p.c * p.d * p.h * p.l) + (p.c * p.e * p.i * p.j * p.l)))
    suffices hh : HasSign .positive ((p.e + (p.b * p.e * p.j) + (p.c * p.e * p.k) + (p.c * p.d * p.h * p.l) + (p.c * p.e * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.e + (p.b * p.e * p.j) + (p.c * p.e * p.k) + (p.c * p.d * p.h * p.l) + (p.c * p.e * p.i * p.j * p.l)) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate46_4 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 46) 4 where
  scale := (1 + (p.b * p.j) + (p.c * p.k) + (p.c * p.i * p.j * p.l))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,((-1 * p.f * p.i) + (p.b * p.g * p.k) + (-1 * p.g * p.i * p.l) + (-1 * p.c * p.f * p.i * p.k)),(p.g + (p.b * p.g * p.j) + (-1 * p.c * p.f * p.i * p.j)),((-1 * p.f) + (-1 * p.g * p.l) + (-1 * p.b * p.f * p.j) + (-1 * p.c * p.f * p.k) + (-1 * p.b * p.g * p.j * p.l)),0,((-1 * p.g * p.k) + (-1 * p.f * p.i * p.j) + (-1 * p.g * p.i * p.j * p.l))]
  numerator := ![((-1 * p.a * p.g * p.k) + (-1 * p.a * p.f * p.i * p.j) + (-1 * p.a * p.g * p.i * p.j * p.l)),0,0,0,(-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.b * p.g * p.h * p.j * p.l)),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns46_4 : Fin 6 → CoefficientSign := ![.zero,.unknown,.unknown,.negative,.positive,.negative]

private theorem rateCorrect46_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns46_4 j) ((certificate46_4 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .unknown ((0 + ((-1 * p.f * p.i) + (p.b * p.g * p.k) + (-1 * p.g * p.i * p.l) + (-1 * p.c * p.f * p.i * p.k))))
    suffices hh : HasSign .unknown (((-1 * p.f * p.i) + (p.b * p.g * p.k) + (-1 * p.g * p.i * p.l) + (-1 * p.c * p.f * p.i * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .unknown ((0 + (p.g + (p.b * p.g * p.j) + (-1 * p.c * p.f * p.i * p.j))))
    suffices hh : HasSign .unknown ((p.g + (p.b * p.g * p.j) + (-1 * p.c * p.f * p.i * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .negative ((0 + ((-1 * p.f) + (-1 * p.g * p.l) + (-1 * p.b * p.f * p.j) + (-1 * p.c * p.f * p.k) + (-1 * p.b * p.g * p.j * p.l))))
    suffices hh : HasSign .negative (((-1 * p.f) + (-1 * p.g * p.l) + (-1 * p.b * p.f * p.j) + (-1 * p.c * p.f * p.k) + (-1 * p.b * p.g * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.f) + (-1 * p.g * p.l) + (-1 * p.b * p.f * p.j) + (-1 * p.c * p.f * p.k) + (-1 * p.b * p.g * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((p.f + (p.g * p.l) + (p.b * p.f * p.j) + (p.c * p.f * p.k) + (p.b * p.g * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive (((1 + (p.b * p.j) + (p.c * p.k) + (p.c * p.i * p.j * p.l)) + 0))
    suffices hh : HasSign .positive ((1 + (p.b * p.j) + (p.c * p.k) + (p.c * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.b * p.j) + (p.c * p.k) + (p.c * p.i * p.j * p.l)) : ℝ)
    positivity
  · change HasSign .negative ((0 + ((-1 * p.g * p.k) + (-1 * p.f * p.i * p.j) + (-1 * p.g * p.i * p.j * p.l))))
    suffices hh : HasSign .negative (((-1 * p.g * p.k) + (-1 * p.f * p.i * p.j) + (-1 * p.g * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.g * p.k) + (-1 * p.f * p.i * p.j) + (-1 * p.g * p.i * p.j * p.l)) : ℝ) < 0
    have hp : 0 < (((p.g * p.k) + (p.f * p.i * p.j) + (p.g * p.i * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns46_4 : Fin 6 → CoefficientSign := ![.negative,.zero,.zero,.zero,.negative,.zero]

private theorem numeratorCorrect46_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns46_4 j) ((certificate46_4 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative (((-1 * p.a * p.g * p.k) + (-1 * p.a * p.f * p.i * p.j) + (-1 * p.a * p.g * p.i * p.j * p.l)))
    suffices hh : HasSign .negative (((-1 * p.a * p.g * p.k) + (-1 * p.a * p.f * p.i * p.j) + (-1 * p.a * p.g * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.a * p.g * p.k) + (-1 * p.a * p.f * p.i * p.j) + (-1 * p.a * p.g * p.i * p.j * p.l)) : ℝ) < 0
    have hp : 0 < (((p.a * p.g * p.k) + (p.a * p.f * p.i * p.j) + (p.a * p.g * p.i * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.b * p.g * p.h * p.j * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.b * p.g * p.h * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.b * p.g * p.h * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.b * p.j) + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.b * p.f * p.h * p.j) + (p.c * p.f * p.h * p.k) + (p.c * p.i * p.j * p.l) + (p.b * p.g * p.h * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate47_4 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 47) 4 where
  scale := (1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k) + (p.c * p.i * p.j * p.l))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![((-1 * p.a * p.g * p.k) + (-1 * p.a * p.f * p.i * p.j) + (-1 * p.a * p.g * p.i * p.j * p.l)),((-1 * p.f * p.i) + (p.b * p.g * p.k) + (-1 * p.g * p.i * p.l) + (-1 * p.a * p.d * p.f * p.i) + (-1 * p.c * p.f * p.i * p.k) + (-1 * p.a * p.d * p.g * p.i * p.l)),(p.g + (p.a * p.d * p.g) + (p.b * p.g * p.j) + (-1 * p.c * p.f * p.i * p.j)),((-1 * p.f) + (-1 * p.g * p.l) + (-1 * p.a * p.d * p.f) + (-1 * p.b * p.f * p.j) + (-1 * p.c * p.f * p.k) + (-1 * p.a * p.d * p.g * p.l) + (-1 * p.b * p.g * p.j * p.l)),0,((-1 * p.g * p.k) + (-1 * p.f * p.i * p.j) + (-1 * p.g * p.i * p.j * p.l))]
  numerator := ![0,0,0,0,(-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.a * p.d * p.g * p.h * p.l) + (-1 * p.a * p.e * p.f * p.i * p.j) + (-1 * p.b * p.g * p.h * p.j * p.l) + (-1 * p.a * p.e * p.g * p.i * p.j * p.l)),0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl

private def rateSigns47_4 : Fin 6 → CoefficientSign := ![.negative,.unknown,.unknown,.negative,.positive,.negative]

private theorem rateCorrect47_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns47_4 j) ((certificate47_4 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((0 + ((-1 * p.a * p.g * p.k) + (-1 * p.a * p.f * p.i * p.j) + (-1 * p.a * p.g * p.i * p.j * p.l))))
    suffices hh : HasSign .negative (((-1 * p.a * p.g * p.k) + (-1 * p.a * p.f * p.i * p.j) + (-1 * p.a * p.g * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.a * p.g * p.k) + (-1 * p.a * p.f * p.i * p.j) + (-1 * p.a * p.g * p.i * p.j * p.l)) : ℝ) < 0
    have hp : 0 < (((p.a * p.g * p.k) + (p.a * p.f * p.i * p.j) + (p.a * p.g * p.i * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .unknown ((0 + ((-1 * p.f * p.i) + (p.b * p.g * p.k) + (-1 * p.g * p.i * p.l) + (-1 * p.a * p.d * p.f * p.i) + (-1 * p.c * p.f * p.i * p.k) + (-1 * p.a * p.d * p.g * p.i * p.l))))
    suffices hh : HasSign .unknown (((-1 * p.f * p.i) + (p.b * p.g * p.k) + (-1 * p.g * p.i * p.l) + (-1 * p.a * p.d * p.f * p.i) + (-1 * p.c * p.f * p.i * p.k) + (-1 * p.a * p.d * p.g * p.i * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .unknown ((0 + (p.g + (p.a * p.d * p.g) + (p.b * p.g * p.j) + (-1 * p.c * p.f * p.i * p.j))))
    suffices hh : HasSign .unknown ((p.g + (p.a * p.d * p.g) + (p.b * p.g * p.j) + (-1 * p.c * p.f * p.i * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .negative ((0 + ((-1 * p.f) + (-1 * p.g * p.l) + (-1 * p.a * p.d * p.f) + (-1 * p.b * p.f * p.j) + (-1 * p.c * p.f * p.k) + (-1 * p.a * p.d * p.g * p.l) + (-1 * p.b * p.g * p.j * p.l))))
    suffices hh : HasSign .negative (((-1 * p.f) + (-1 * p.g * p.l) + (-1 * p.a * p.d * p.f) + (-1 * p.b * p.f * p.j) + (-1 * p.c * p.f * p.k) + (-1 * p.a * p.d * p.g * p.l) + (-1 * p.b * p.g * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.f) + (-1 * p.g * p.l) + (-1 * p.a * p.d * p.f) + (-1 * p.b * p.f * p.j) + (-1 * p.c * p.f * p.k) + (-1 * p.a * p.d * p.g * p.l) + (-1 * p.b * p.g * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((p.f + (p.g * p.l) + (p.a * p.d * p.f) + (p.b * p.f * p.j) + (p.c * p.f * p.k) + (p.a * p.d * p.g * p.l) + (p.b * p.g * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive (((1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k) + (p.c * p.i * p.j * p.l)) + 0))
    suffices hh : HasSign .positive ((1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k) + (p.c * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k) + (p.c * p.i * p.j * p.l)) : ℝ)
    positivity
  · change HasSign .negative ((0 + ((-1 * p.g * p.k) + (-1 * p.f * p.i * p.j) + (-1 * p.g * p.i * p.j * p.l))))
    suffices hh : HasSign .negative (((-1 * p.g * p.k) + (-1 * p.f * p.i * p.j) + (-1 * p.g * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.g * p.k) + (-1 * p.f * p.i * p.j) + (-1 * p.g * p.i * p.j * p.l)) : ℝ) < 0
    have hp : 0 < (((p.g * p.k) + (p.f * p.i * p.j) + (p.g * p.i * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns47_4 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.zero,.negative,.zero]

private theorem numeratorCorrect47_4 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns47_4 j) ((certificate47_4 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.a * p.d * p.g * p.h * p.l) + (-1 * p.a * p.e * p.f * p.i * p.j) + (-1 * p.b * p.g * p.h * p.j * p.l) + (-1 * p.a * p.e * p.g * p.i * p.j * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.a * p.d * p.g * p.h * p.l) + (-1 * p.a * p.e * p.f * p.i * p.j) + (-1 * p.b * p.g * p.h * p.j * p.l) + (-1 * p.a * p.e * p.g * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.a * p.d * p.g * p.h * p.l) + (-1 * p.a * p.e * p.f * p.i * p.j) + (-1 * p.b * p.g * p.h * p.j * p.l) + (-1 * p.a * p.e * p.g * p.i * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.a * p.d * p.f * p.h) + (p.a * p.e * p.g * p.k) + (p.b * p.f * p.h * p.j) + (p.c * p.f * p.h * p.k) + (p.c * p.i * p.j * p.l) + (p.a * p.d * p.g * p.h * p.l) + (p.a * p.e * p.f * p.i * p.j) + (p.b * p.g * p.h * p.j * p.l) + (p.a * p.e * p.g * p.i * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate48_0 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 48) 0 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,p.e,(-1 * p.d)]
  numerator := ![(-1 + (-1 * p.a * p.d)),(p.b * p.d),((p.e * p.g) + (-1 * p.c * p.d)),(-1 * p.e * p.f),0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl

private def rateSigns48_0 : Fin 6 → CoefficientSign := ![.positive,.zero,.zero,.zero,.positive,.negative]

private theorem rateCorrect48_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns48_0 j) ((certificate48_0 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.e))
    suffices hh : HasSign .positive (p.e) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.e : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.d)))
    suffices hh : HasSign .negative ((-1 * p.d)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.d) : ℝ) < 0
    have hp : 0 < (p.d : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns48_0 : Fin 6 → CoefficientSign := ![.negative,.positive,.unknown,.negative,.zero,.zero]

private theorem numeratorCorrect48_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns48_0 j) ((certificate48_0 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((-1 + (-1 * p.a * p.d)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((p.b * p.d))
    suffices hh : HasSign .positive ((p.b * p.d)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.b * p.d) : ℝ)
    positivity
  · change HasSign .unknown (((p.e * p.g) + (-1 * p.c * p.d)))
    suffices hh : HasSign .unknown (((p.e * p.g) + (-1 * p.c * p.d))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .negative ((-1 * p.e * p.f))
    suffices hh : HasSign .negative ((-1 * p.e * p.f)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.e * p.f) : ℝ) < 0
    have hp : 0 < ((p.e * p.f) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate48_1 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 48) 1 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,p.j]
  numerator := ![(p.a * p.j),(-1 + (-1 * p.b * p.j)),(p.c * p.j),0,0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl

private def rateSigns48_1 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.zero,.zero,.positive]

private theorem rateCorrect48_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns48_1 j) ((certificate48_1 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.j))
    suffices hh : HasSign .positive (p.j) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.j : ℝ)
    positivity

private def numeratorSigns48_1 : Fin 6 → CoefficientSign := ![.positive,.negative,.positive,.zero,.zero,.zero]

private theorem numeratorCorrect48_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns48_1 j) ((certificate48_1 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((p.a * p.j))
    suffices hh : HasSign .positive ((p.a * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a * p.j) : ℝ)
    positivity
  · change HasSign .negative ((-1 + (-1 * p.b * p.j)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.b * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.b * p.j)) : ℝ) < 0
    have hp : 0 < ((1 + (p.b * p.j)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((p.c * p.j))
    suffices hh : HasSign .positive ((p.c * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.c * p.j) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate48_2 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 48) 2 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,(-1 * p.k)]
  numerator := ![(-1 * p.a * p.k),(p.b * p.k),(-1 + (-1 * p.c * p.k)),(-1 * p.l),0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl

private def rateSigns48_2 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.zero,.zero,.negative]

private theorem rateCorrect48_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns48_2 j) ((certificate48_2 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.k)))
    suffices hh : HasSign .negative ((-1 * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.k) : ℝ) < 0
    have hp : 0 < (p.k : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns48_2 : Fin 6 → CoefficientSign := ![.negative,.positive,.negative,.negative,.zero,.zero]

private theorem numeratorCorrect48_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns48_2 j) ((certificate48_2 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((-1 * p.a * p.k))
    suffices hh : HasSign .negative ((-1 * p.a * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.a * p.k) : ℝ) < 0
    have hp : 0 < ((p.a * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((p.b * p.k))
    suffices hh : HasSign .positive ((p.b * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.b * p.k) : ℝ)
    positivity
  · change HasSign .negative ((-1 + (-1 * p.c * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.c * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.c * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((-1 * p.l))
    suffices hh : HasSign .negative ((-1 * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.l) : ℝ) < 0
    have hp : 0 < (p.l : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate48_3 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 48) 3 where
  scale := 1
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,p.h,0]
  numerator := ![0,p.i,(p.g * p.h),(-1 + (-1 * p.f * p.h)),0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl

private def rateSigns48_3 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.positive,.positive,.zero]

private theorem rateCorrect48_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns48_3 j) ((certificate48_3 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((1 + 0))
    suffices hh : HasSign .positive (1) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (1 : ℝ)
    positivity
  · change HasSign .positive ((0 + p.h))
    suffices hh : HasSign .positive (p.h) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.h : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns48_3 : Fin 6 → CoefficientSign := ![.zero,.positive,.positive,.negative,.zero,.zero]

private theorem numeratorCorrect48_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns48_3 j) ((certificate48_3 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (p.i)
    suffices hh : HasSign .positive (p.i) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.i : ℝ)
    positivity
  · change HasSign .positive ((p.g * p.h))
    suffices hh : HasSign .positive ((p.g * p.h)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.g * p.h) : ℝ)
    positivity
  · change HasSign .negative ((-1 + (-1 * p.f * p.h)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.f * p.h)) : ℝ) < 0
    have hp : 0 < ((1 + (p.f * p.h)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate49_1 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 49) 1 where
  scale := (1 + (p.a * p.d))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![(p.a * p.j),0,0,0,(p.a * p.e * p.j),p.j]
  numerator := ![0,(-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j)),((p.c * p.j) + (p.a * p.e * p.g * p.j)),(-1 * p.a * p.e * p.f * p.j),0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl

private def rateSigns49_1 : Fin 6 → CoefficientSign := ![.positive,.positive,.zero,.zero,.positive,.positive]

private theorem rateCorrect49_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns49_1 j) ((certificate49_1 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((0 + (p.a * p.j)))
    suffices hh : HasSign .positive ((p.a * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a * p.j) : ℝ)
    positivity
  · change HasSign .positive (((1 + (p.a * p.d)) + 0))
    suffices hh : HasSign .positive ((1 + (p.a * p.d))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.a * p.d)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + (p.a * p.e * p.j)))
    suffices hh : HasSign .positive ((p.a * p.e * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a * p.e * p.j) : ℝ)
    positivity
  · change HasSign .positive ((0 + p.j))
    suffices hh : HasSign .positive (p.j) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.j : ℝ)
    positivity

private def numeratorSigns49_1 : Fin 6 → CoefficientSign := ![.zero,.negative,.positive,.negative,.zero,.zero]

private theorem numeratorCorrect49_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns49_1 j) ((certificate49_1 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.b * p.j)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive (((p.c * p.j) + (p.a * p.e * p.g * p.j)))
    suffices hh : HasSign .positive (((p.c * p.j) + (p.a * p.e * p.g * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (((p.c * p.j) + (p.a * p.e * p.g * p.j)) : ℝ)
    positivity
  · change HasSign .negative ((-1 * p.a * p.e * p.f * p.j))
    suffices hh : HasSign .negative ((-1 * p.a * p.e * p.f * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.a * p.e * p.f * p.j) : ℝ) < 0
    have hp : 0 < ((p.a * p.e * p.f * p.j) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate49_2 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 49) 2 where
  scale := (1 + (p.a * p.d))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![(-1 * p.a * p.k),0,0,0,(-1 * p.a * p.e * p.k),(-1 * p.k)]
  numerator := ![0,(p.b * p.k),(-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k) + (-1 * p.a * p.e * p.g * p.k)),((-1 * p.l) + (-1 * p.a * p.d * p.l) + (p.a * p.e * p.f * p.k)),0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl

private def rateSigns49_2 : Fin 6 → CoefficientSign := ![.negative,.zero,.positive,.zero,.negative,.negative]

private theorem rateCorrect49_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns49_2 j) ((certificate49_2 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((0 + (-1 * p.a * p.k)))
    suffices hh : HasSign .negative ((-1 * p.a * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.a * p.k) : ℝ) < 0
    have hp : 0 < ((p.a * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (((1 + (p.a * p.d)) + 0))
    suffices hh : HasSign .positive ((1 + (p.a * p.d))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.a * p.d)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.a * p.e * p.k)))
    suffices hh : HasSign .negative ((-1 * p.a * p.e * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.a * p.e * p.k) : ℝ) < 0
    have hp : 0 < ((p.a * p.e * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((0 + (-1 * p.k)))
    suffices hh : HasSign .negative ((-1 * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.k) : ℝ) < 0
    have hp : 0 < (p.k : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns49_2 : Fin 6 → CoefficientSign := ![.zero,.positive,.negative,.unknown,.zero,.zero]

private theorem numeratorCorrect49_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns49_2 j) ((certificate49_2 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.b * p.k))
    suffices hh : HasSign .positive ((p.b * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.b * p.k) : ℝ)
    positivity
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k) + (-1 * p.a * p.e * p.g * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k) + (-1 * p.a * p.e * p.g * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k) + (-1 * p.a * p.e * p.g * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.c * p.k) + (p.a * p.e * p.g * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .unknown (((-1 * p.l) + (-1 * p.a * p.d * p.l) + (p.a * p.e * p.f * p.k)))
    suffices hh : HasSign .unknown (((-1 * p.l) + (-1 * p.a * p.d * p.l) + (p.a * p.e * p.f * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate49_3 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 49) 3 where
  scale := (1 + (p.a * p.d))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,(p.h + (p.a * p.d * p.h)),0]
  numerator := ![0,(p.i + (p.a * p.d * p.i)),((p.g * p.h) + (p.a * p.d * p.g * p.h)),(-1 + (-1 * p.a * p.d) + (-1 * p.f * p.h) + (-1 * p.a * p.d * p.f * p.h)),0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl

private def rateSigns49_3 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.positive,.positive,.zero]

private theorem rateCorrect49_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns49_3 j) ((certificate49_3 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (((1 + (p.a * p.d)) + 0))
    suffices hh : HasSign .positive ((1 + (p.a * p.d))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.a * p.d)) : ℝ)
    positivity
  · change HasSign .positive ((0 + (p.h + (p.a * p.d * p.h))))
    suffices hh : HasSign .positive ((p.h + (p.a * p.d * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.h + (p.a * p.d * p.h)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def numeratorSigns49_3 : Fin 6 → CoefficientSign := ![.zero,.positive,.positive,.negative,.zero,.zero]

private theorem numeratorCorrect49_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns49_3 j) ((certificate49_3 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.i + (p.a * p.d * p.i)))
    suffices hh : HasSign .positive ((p.i + (p.a * p.d * p.i))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.i + (p.a * p.d * p.i)) : ℝ)
    positivity
  · change HasSign .positive (((p.g * p.h) + (p.a * p.d * p.g * p.h)))
    suffices hh : HasSign .positive (((p.g * p.h) + (p.a * p.d * p.g * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (((p.g * p.h) + (p.a * p.d * p.g * p.h)) : ℝ)
    positivity
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.f * p.h) + (-1 * p.a * p.d * p.f * p.h)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.f * p.h) + (-1 * p.a * p.d * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.f * p.h) + (-1 * p.a * p.d * p.f * p.h)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.f * p.h) + (p.a * p.d * p.f * p.h)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate50_0 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 50) 0 where
  scale := (1 + (p.b * p.j))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,(p.b * p.d),0,0,(p.e + (p.b * p.e * p.j)),(-1 * p.d)]
  numerator := ![(-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j)),0,((p.e * p.g) + (-1 * p.c * p.d) + (p.b * p.e * p.g * p.j)),((-1 * p.e * p.f) + (-1 * p.b * p.e * p.f * p.j)),0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl

private def rateSigns50_0 : Fin 6 → CoefficientSign := ![.positive,.positive,.zero,.zero,.positive,.negative]

private theorem rateCorrect50_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns50_0 j) ((certificate50_0 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive (((1 + (p.b * p.j)) + 0))
    suffices hh : HasSign .positive ((1 + (p.b * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.b * p.j)) : ℝ)
    positivity
  · change HasSign .positive ((0 + (p.b * p.d)))
    suffices hh : HasSign .positive ((p.b * p.d)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.b * p.d) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + (p.e + (p.b * p.e * p.j))))
    suffices hh : HasSign .positive ((p.e + (p.b * p.e * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.e + (p.b * p.e * p.j)) : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.d)))
    suffices hh : HasSign .negative ((-1 * p.d)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.d) : ℝ) < 0
    have hp : 0 < (p.d : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns50_0 : Fin 6 → CoefficientSign := ![.negative,.zero,.unknown,.negative,.zero,.zero]

private theorem numeratorCorrect50_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns50_0 j) ((certificate50_0 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.b * p.j)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .unknown (((p.e * p.g) + (-1 * p.c * p.d) + (p.b * p.e * p.g * p.j)))
    suffices hh : HasSign .unknown (((p.e * p.g) + (-1 * p.c * p.d) + (p.b * p.e * p.g * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .negative (((-1 * p.e * p.f) + (-1 * p.b * p.e * p.f * p.j)))
    suffices hh : HasSign .negative (((-1 * p.e * p.f) + (-1 * p.b * p.e * p.f * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.e * p.f) + (-1 * p.b * p.e * p.f * p.j)) : ℝ) < 0
    have hp : 0 < (((p.e * p.f) + (p.b * p.e * p.f * p.j)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate50_2 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 50) 2 where
  scale := (1 + (p.b * p.j))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,(p.b * p.k),0,0,0,(-1 * p.k)]
  numerator := ![(-1 * p.a * p.k),0,(-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k)),((-1 * p.l) + (-1 * p.b * p.j * p.l)),0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl

private def rateSigns50_2 : Fin 6 → CoefficientSign := ![.zero,.positive,.positive,.zero,.zero,.negative]

private theorem rateCorrect50_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns50_2 j) ((certificate50_2 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + (p.b * p.k)))
    suffices hh : HasSign .positive ((p.b * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.b * p.k) : ℝ)
    positivity
  · change HasSign .positive (((1 + (p.b * p.j)) + 0))
    suffices hh : HasSign .positive ((1 + (p.b * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.b * p.j)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.k)))
    suffices hh : HasSign .negative ((-1 * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.k) : ℝ) < 0
    have hp : 0 < (p.k : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns50_2 : Fin 6 → CoefficientSign := ![.negative,.zero,.negative,.negative,.zero,.zero]

private theorem numeratorCorrect50_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns50_2 j) ((certificate50_2 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((-1 * p.a * p.k))
    suffices hh : HasSign .negative ((-1 * p.a * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.a * p.k) : ℝ) < 0
    have hp : 0 < ((p.a * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.b * p.j) + (p.c * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative (((-1 * p.l) + (-1 * p.b * p.j * p.l)))
    suffices hh : HasSign .negative (((-1 * p.l) + (-1 * p.b * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.l) + (-1 * p.b * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((p.l + (p.b * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate50_3 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 50) 3 where
  scale := (1 + (p.b * p.j))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,p.i,0,0,(p.h + (p.b * p.h * p.j)),(p.i * p.j)]
  numerator := ![(p.a * p.i * p.j),0,((p.g * p.h) + (p.c * p.i * p.j) + (p.b * p.g * p.h * p.j)),(-1 + (-1 * p.b * p.j) + (-1 * p.f * p.h) + (-1 * p.b * p.f * p.h * p.j)),0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl

private def rateSigns50_3 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.positive,.positive,.positive]

private theorem rateCorrect50_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns50_3 j) ((certificate50_3 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.i))
    suffices hh : HasSign .positive (p.i) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.i : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (((1 + (p.b * p.j)) + 0))
    suffices hh : HasSign .positive ((1 + (p.b * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.b * p.j)) : ℝ)
    positivity
  · change HasSign .positive ((0 + (p.h + (p.b * p.h * p.j))))
    suffices hh : HasSign .positive ((p.h + (p.b * p.h * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.h + (p.b * p.h * p.j)) : ℝ)
    positivity
  · change HasSign .positive ((0 + (p.i * p.j)))
    suffices hh : HasSign .positive ((p.i * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.i * p.j) : ℝ)
    positivity

private def numeratorSigns50_3 : Fin 6 → CoefficientSign := ![.positive,.zero,.positive,.negative,.zero,.zero]

private theorem numeratorCorrect50_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns50_3 j) ((certificate50_3 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((p.a * p.i * p.j))
    suffices hh : HasSign .positive ((p.a * p.i * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a * p.i * p.j) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (((p.g * p.h) + (p.c * p.i * p.j) + (p.b * p.g * p.h * p.j)))
    suffices hh : HasSign .positive (((p.g * p.h) + (p.c * p.i * p.j) + (p.b * p.g * p.h * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (((p.g * p.h) + (p.c * p.i * p.j) + (p.b * p.g * p.h * p.j)) : ℝ)
    positivity
  · change HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.f * p.h) + (-1 * p.b * p.f * p.h * p.j)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.f * p.h) + (-1 * p.b * p.f * p.h * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.b * p.j) + (-1 * p.f * p.h) + (-1 * p.b * p.f * p.h * p.j)) : ℝ) < 0
    have hp : 0 < ((1 + (p.b * p.j) + (p.f * p.h) + (p.b * p.f * p.h * p.j)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate51_2 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 51) 2 where
  scale := (1 + (p.a * p.d) + (p.b * p.j))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![(-1 * p.a * p.k),(p.b * p.k),0,0,(-1 * p.a * p.e * p.k),(-1 * p.k)]
  numerator := ![0,0,(-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.a * p.e * p.g * p.k)),((-1 * p.l) + (-1 * p.a * p.d * p.l) + (-1 * p.b * p.j * p.l) + (p.a * p.e * p.f * p.k)),0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl

private def rateSigns51_2 : Fin 6 → CoefficientSign := ![.negative,.positive,.positive,.zero,.negative,.negative]

private theorem rateCorrect51_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns51_2 j) ((certificate51_2 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((0 + (-1 * p.a * p.k)))
    suffices hh : HasSign .negative ((-1 * p.a * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.a * p.k) : ℝ) < 0
    have hp : 0 < ((p.a * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((0 + (p.b * p.k)))
    suffices hh : HasSign .positive ((p.b * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.b * p.k) : ℝ)
    positivity
  · change HasSign .positive (((1 + (p.a * p.d) + (p.b * p.j)) + 0))
    suffices hh : HasSign .positive ((1 + (p.a * p.d) + (p.b * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.a * p.d) + (p.b * p.j)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.a * p.e * p.k)))
    suffices hh : HasSign .negative ((-1 * p.a * p.e * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.a * p.e * p.k) : ℝ) < 0
    have hp : 0 < ((p.a * p.e * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((0 + (-1 * p.k)))
    suffices hh : HasSign .negative ((-1 * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.k) : ℝ) < 0
    have hp : 0 < (p.k : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns51_2 : Fin 6 → CoefficientSign := ![.zero,.zero,.negative,.unknown,.zero,.zero]

private theorem numeratorCorrect51_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns51_2 j) ((certificate51_2 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.a * p.e * p.g * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.a * p.e * p.g * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.a * p.e * p.g * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k) + (p.a * p.e * p.g * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .unknown (((-1 * p.l) + (-1 * p.a * p.d * p.l) + (-1 * p.b * p.j * p.l) + (p.a * p.e * p.f * p.k)))
    suffices hh : HasSign .unknown (((-1 * p.l) + (-1 * p.a * p.d * p.l) + (-1 * p.b * p.j * p.l) + (p.a * p.e * p.f * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate51_3 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 51) 3 where
  scale := (1 + (p.a * p.d) + (p.b * p.j))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![(p.a * p.i * p.j),(p.i + (p.a * p.d * p.i)),0,0,(p.h + (p.a * p.d * p.h) + (p.b * p.h * p.j) + (p.a * p.e * p.i * p.j)),(p.i * p.j)]
  numerator := ![0,0,((p.g * p.h) + (p.c * p.i * p.j) + (p.a * p.d * p.g * p.h) + (p.b * p.g * p.h * p.j) + (p.a * p.e * p.g * p.i * p.j)),(-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.f * p.h) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.a * p.e * p.f * p.i * p.j)),0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl

private def rateSigns51_3 : Fin 6 → CoefficientSign := ![.positive,.positive,.zero,.positive,.positive,.positive]

private theorem rateCorrect51_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns51_3 j) ((certificate51_3 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((0 + (p.a * p.i * p.j)))
    suffices hh : HasSign .positive ((p.a * p.i * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a * p.i * p.j) : ℝ)
    positivity
  · change HasSign .positive ((0 + (p.i + (p.a * p.d * p.i))))
    suffices hh : HasSign .positive ((p.i + (p.a * p.d * p.i))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.i + (p.a * p.d * p.i)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (((1 + (p.a * p.d) + (p.b * p.j)) + 0))
    suffices hh : HasSign .positive ((1 + (p.a * p.d) + (p.b * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.a * p.d) + (p.b * p.j)) : ℝ)
    positivity
  · change HasSign .positive ((0 + (p.h + (p.a * p.d * p.h) + (p.b * p.h * p.j) + (p.a * p.e * p.i * p.j))))
    suffices hh : HasSign .positive ((p.h + (p.a * p.d * p.h) + (p.b * p.h * p.j) + (p.a * p.e * p.i * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.h + (p.a * p.d * p.h) + (p.b * p.h * p.j) + (p.a * p.e * p.i * p.j)) : ℝ)
    positivity
  · change HasSign .positive ((0 + (p.i * p.j)))
    suffices hh : HasSign .positive ((p.i * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.i * p.j) : ℝ)
    positivity

private def numeratorSigns51_3 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.negative,.zero,.zero]

private theorem numeratorCorrect51_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns51_3 j) ((certificate51_3 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (((p.g * p.h) + (p.c * p.i * p.j) + (p.a * p.d * p.g * p.h) + (p.b * p.g * p.h * p.j) + (p.a * p.e * p.g * p.i * p.j)))
    suffices hh : HasSign .positive (((p.g * p.h) + (p.c * p.i * p.j) + (p.a * p.d * p.g * p.h) + (p.b * p.g * p.h * p.j) + (p.a * p.e * p.g * p.i * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (((p.g * p.h) + (p.c * p.i * p.j) + (p.a * p.d * p.g * p.h) + (p.b * p.g * p.h * p.j) + (p.a * p.e * p.g * p.i * p.j)) : ℝ)
    positivity
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.f * p.h) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.a * p.e * p.f * p.i * p.j)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.f * p.h) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.a * p.e * p.f * p.i * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.f * p.h) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.a * p.e * p.f * p.i * p.j)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.b * p.j) + (p.f * p.h) + (p.a * p.d * p.f * p.h) + (p.b * p.f * p.h * p.j) + (p.a * p.e * p.f * p.i * p.j)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate52_0 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 52) 0 where
  scale := (1 + (p.c * p.k))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,((p.e * p.g) + (-1 * p.c * p.d)),0,(p.e + (p.c * p.e * p.k)),((-1 * p.d) + (-1 * p.e * p.g * p.k))]
  numerator := ![(-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k) + (-1 * p.a * p.e * p.g * p.k)),((p.b * p.d) + (p.b * p.e * p.g * p.k)),0,((-1 * p.e * p.f) + (p.c * p.d * p.l) + (-1 * p.e * p.g * p.l) + (-1 * p.c * p.e * p.f * p.k)),0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl

private def rateSigns52_0 : Fin 6 → CoefficientSign := ![.positive,.zero,.unknown,.zero,.positive,.negative]

private theorem rateCorrect52_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns52_0 j) ((certificate52_0 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive (((1 + (p.c * p.k)) + 0))
    suffices hh : HasSign .positive ((1 + (p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.c * p.k)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .unknown ((0 + ((p.e * p.g) + (-1 * p.c * p.d))))
    suffices hh : HasSign .unknown (((p.e * p.g) + (-1 * p.c * p.d))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + (p.e + (p.c * p.e * p.k))))
    suffices hh : HasSign .positive ((p.e + (p.c * p.e * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.e + (p.c * p.e * p.k)) : ℝ)
    positivity
  · change HasSign .negative ((0 + ((-1 * p.d) + (-1 * p.e * p.g * p.k))))
    suffices hh : HasSign .negative (((-1 * p.d) + (-1 * p.e * p.g * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.d) + (-1 * p.e * p.g * p.k)) : ℝ) < 0
    have hp : 0 < ((p.d + (p.e * p.g * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns52_0 : Fin 6 → CoefficientSign := ![.negative,.positive,.zero,.unknown,.zero,.zero]

private theorem numeratorCorrect52_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns52_0 j) ((certificate52_0 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k) + (-1 * p.a * p.e * p.g * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k) + (-1 * p.a * p.e * p.g * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k) + (-1 * p.a * p.e * p.g * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.c * p.k) + (p.a * p.e * p.g * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive (((p.b * p.d) + (p.b * p.e * p.g * p.k)))
    suffices hh : HasSign .positive (((p.b * p.d) + (p.b * p.e * p.g * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (((p.b * p.d) + (p.b * p.e * p.g * p.k)) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .unknown (((-1 * p.e * p.f) + (p.c * p.d * p.l) + (-1 * p.e * p.g * p.l) + (-1 * p.c * p.e * p.f * p.k)))
    suffices hh : HasSign .unknown (((-1 * p.e * p.f) + (p.c * p.d * p.l) + (-1 * p.e * p.g * p.l) + (-1 * p.c * p.e * p.f * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate52_1 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 52) 1 where
  scale := (1 + (p.c * p.k))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,(p.c * p.j),0,0,p.j]
  numerator := ![(p.a * p.j),(-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k)),0,(-1 * p.c * p.j * p.l),0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl

private def rateSigns52_1 : Fin 6 → CoefficientSign := ![.zero,.positive,.positive,.zero,.zero,.positive]

private theorem rateCorrect52_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns52_1 j) ((certificate52_1 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (((1 + (p.c * p.k)) + 0))
    suffices hh : HasSign .positive ((1 + (p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.c * p.k)) : ℝ)
    positivity
  · change HasSign .positive ((0 + (p.c * p.j)))
    suffices hh : HasSign .positive ((p.c * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.c * p.j) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + p.j))
    suffices hh : HasSign .positive (p.j) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.j : ℝ)
    positivity

private def numeratorSigns52_1 : Fin 6 → CoefficientSign := ![.positive,.negative,.zero,.negative,.zero,.zero]

private theorem numeratorCorrect52_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns52_1 j) ((certificate52_1 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((p.a * p.j))
    suffices hh : HasSign .positive ((p.a * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a * p.j) : ℝ)
    positivity
  · change HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.b * p.j) + (p.c * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 * p.c * p.j * p.l))
    suffices hh : HasSign .negative ((-1 * p.c * p.j * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.c * p.j * p.l) : ℝ) < 0
    have hp : 0 < ((p.c * p.j * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate52_3 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 52) 3 where
  scale := (1 + (p.c * p.k))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,(p.g * p.h),0,(p.h + (p.c * p.h * p.k)),(-1 * p.g * p.h * p.k)]
  numerator := ![(-1 * p.a * p.g * p.h * p.k),(p.i + (p.c * p.i * p.k) + (p.b * p.g * p.h * p.k)),0,(-1 + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.c * p.f * p.h * p.k)),0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl

private def rateSigns52_3 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.positive,.positive,.negative]

private theorem rateCorrect52_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns52_3 j) ((certificate52_3 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + (p.g * p.h)))
    suffices hh : HasSign .positive ((p.g * p.h)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.g * p.h) : ℝ)
    positivity
  · change HasSign .positive (((1 + (p.c * p.k)) + 0))
    suffices hh : HasSign .positive ((1 + (p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.c * p.k)) : ℝ)
    positivity
  · change HasSign .positive ((0 + (p.h + (p.c * p.h * p.k))))
    suffices hh : HasSign .positive ((p.h + (p.c * p.h * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.h + (p.c * p.h * p.k)) : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.g * p.h * p.k)))
    suffices hh : HasSign .negative ((-1 * p.g * p.h * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.g * p.h * p.k) : ℝ) < 0
    have hp : 0 < ((p.g * p.h * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns52_3 : Fin 6 → CoefficientSign := ![.negative,.positive,.zero,.negative,.zero,.zero]

private theorem numeratorCorrect52_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns52_3 j) ((certificate52_3 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((-1 * p.a * p.g * p.h * p.k))
    suffices hh : HasSign .negative ((-1 * p.a * p.g * p.h * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.a * p.g * p.h * p.k) : ℝ) < 0
    have hp : 0 < ((p.a * p.g * p.h * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((p.i + (p.c * p.i * p.k) + (p.b * p.g * p.h * p.k)))
    suffices hh : HasSign .positive ((p.i + (p.c * p.i * p.k) + (p.b * p.g * p.h * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.i + (p.c * p.i * p.k) + (p.b * p.g * p.h * p.k)) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.c * p.f * p.h * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.c * p.f * p.h * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.c * p.f * p.h * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.c * p.f * p.h * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate53_1 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 53) 1 where
  scale := (1 + (p.a * p.d) + (p.c * p.k) + (p.a * p.e * p.g * p.k))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![(p.a * p.j),0,((p.c * p.j) + (p.a * p.e * p.g * p.j)),0,(p.a * p.e * p.j),p.j]
  numerator := ![0,(-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.a * p.e * p.g * p.k)),0,((-1 * p.c * p.j * p.l) + (-1 * p.a * p.e * p.f * p.j) + (-1 * p.a * p.e * p.g * p.j * p.l)),0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl

private def rateSigns53_1 : Fin 6 → CoefficientSign := ![.positive,.positive,.positive,.zero,.positive,.positive]

private theorem rateCorrect53_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns53_1 j) ((certificate53_1 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((0 + (p.a * p.j)))
    suffices hh : HasSign .positive ((p.a * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a * p.j) : ℝ)
    positivity
  · change HasSign .positive (((1 + (p.a * p.d) + (p.c * p.k) + (p.a * p.e * p.g * p.k)) + 0))
    suffices hh : HasSign .positive ((1 + (p.a * p.d) + (p.c * p.k) + (p.a * p.e * p.g * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.a * p.d) + (p.c * p.k) + (p.a * p.e * p.g * p.k)) : ℝ)
    positivity
  · change HasSign .positive ((0 + ((p.c * p.j) + (p.a * p.e * p.g * p.j))))
    suffices hh : HasSign .positive (((p.c * p.j) + (p.a * p.e * p.g * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (((p.c * p.j) + (p.a * p.e * p.g * p.j)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + (p.a * p.e * p.j)))
    suffices hh : HasSign .positive ((p.a * p.e * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a * p.e * p.j) : ℝ)
    positivity
  · change HasSign .positive ((0 + p.j))
    suffices hh : HasSign .positive (p.j) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.j : ℝ)
    positivity

private def numeratorSigns53_1 : Fin 6 → CoefficientSign := ![.zero,.negative,.zero,.negative,.zero,.zero]

private theorem numeratorCorrect53_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns53_1 j) ((certificate53_1 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.a * p.e * p.g * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.a * p.e * p.g * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.a * p.e * p.g * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k) + (p.a * p.e * p.g * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative (((-1 * p.c * p.j * p.l) + (-1 * p.a * p.e * p.f * p.j) + (-1 * p.a * p.e * p.g * p.j * p.l)))
    suffices hh : HasSign .negative (((-1 * p.c * p.j * p.l) + (-1 * p.a * p.e * p.f * p.j) + (-1 * p.a * p.e * p.g * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.c * p.j * p.l) + (-1 * p.a * p.e * p.f * p.j) + (-1 * p.a * p.e * p.g * p.j * p.l)) : ℝ) < 0
    have hp : 0 < (((p.c * p.j * p.l) + (p.a * p.e * p.f * p.j) + (p.a * p.e * p.g * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate53_3 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 53) 3 where
  scale := (1 + (p.a * p.d) + (p.c * p.k) + (p.a * p.e * p.g * p.k))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![(-1 * p.a * p.g * p.h * p.k),0,((p.g * p.h) + (p.a * p.d * p.g * p.h)),0,(p.h + (p.a * p.d * p.h) + (p.c * p.h * p.k)),(-1 * p.g * p.h * p.k)]
  numerator := ![0,(p.i + (p.a * p.d * p.i) + (p.c * p.i * p.k) + (p.b * p.g * p.h * p.k) + (p.a * p.e * p.g * p.i * p.k)),0,(-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.a * p.d * p.g * p.h * p.l)),0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl

private def rateSigns53_3 : Fin 6 → CoefficientSign := ![.negative,.zero,.positive,.positive,.positive,.negative]

private theorem rateCorrect53_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns53_3 j) ((certificate53_3 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((0 + (-1 * p.a * p.g * p.h * p.k)))
    suffices hh : HasSign .negative ((-1 * p.a * p.g * p.h * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.a * p.g * p.h * p.k) : ℝ) < 0
    have hp : 0 < ((p.a * p.g * p.h * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + ((p.g * p.h) + (p.a * p.d * p.g * p.h))))
    suffices hh : HasSign .positive (((p.g * p.h) + (p.a * p.d * p.g * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (((p.g * p.h) + (p.a * p.d * p.g * p.h)) : ℝ)
    positivity
  · change HasSign .positive (((1 + (p.a * p.d) + (p.c * p.k) + (p.a * p.e * p.g * p.k)) + 0))
    suffices hh : HasSign .positive ((1 + (p.a * p.d) + (p.c * p.k) + (p.a * p.e * p.g * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.a * p.d) + (p.c * p.k) + (p.a * p.e * p.g * p.k)) : ℝ)
    positivity
  · change HasSign .positive ((0 + (p.h + (p.a * p.d * p.h) + (p.c * p.h * p.k))))
    suffices hh : HasSign .positive ((p.h + (p.a * p.d * p.h) + (p.c * p.h * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.h + (p.a * p.d * p.h) + (p.c * p.h * p.k)) : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.g * p.h * p.k)))
    suffices hh : HasSign .negative ((-1 * p.g * p.h * p.k)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.g * p.h * p.k) : ℝ) < 0
    have hp : 0 < ((p.g * p.h * p.k) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns53_3 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.negative,.zero,.zero]

private theorem numeratorCorrect53_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns53_3 j) ((certificate53_3 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((p.i + (p.a * p.d * p.i) + (p.c * p.i * p.k) + (p.b * p.g * p.h * p.k) + (p.a * p.e * p.g * p.i * p.k)))
    suffices hh : HasSign .positive ((p.i + (p.a * p.d * p.i) + (p.c * p.i * p.k) + (p.b * p.g * p.h * p.k) + (p.a * p.e * p.g * p.i * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.i + (p.a * p.d * p.i) + (p.c * p.i * p.k) + (p.b * p.g * p.h * p.k) + (p.a * p.e * p.g * p.i * p.k)) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.a * p.d * p.g * p.h * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.a * p.d * p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.a * p.d * p.g * p.h * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.a * p.d * p.f * p.h) + (p.a * p.e * p.g * p.k) + (p.c * p.f * p.h * p.k) + (p.a * p.d * p.g * p.h * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate54_0 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 54) 0 where
  scale := (1 + (p.b * p.j) + (p.c * p.k))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,((p.b * p.d) + (p.b * p.e * p.g * p.k)),((p.e * p.g) + (-1 * p.c * p.d) + (p.b * p.e * p.g * p.j)),0,(p.e + (p.b * p.e * p.j) + (p.c * p.e * p.k)),((-1 * p.d) + (-1 * p.e * p.g * p.k))]
  numerator := ![(-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.a * p.e * p.g * p.k)),0,0,((-1 * p.e * p.f) + (p.c * p.d * p.l) + (-1 * p.e * p.g * p.l) + (-1 * p.b * p.e * p.f * p.j) + (-1 * p.c * p.e * p.f * p.k) + (-1 * p.b * p.e * p.g * p.j * p.l)),0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl

private def rateSigns54_0 : Fin 6 → CoefficientSign := ![.positive,.positive,.unknown,.zero,.positive,.negative]

private theorem rateCorrect54_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns54_0 j) ((certificate54_0 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive (((1 + (p.b * p.j) + (p.c * p.k)) + 0))
    suffices hh : HasSign .positive ((1 + (p.b * p.j) + (p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.b * p.j) + (p.c * p.k)) : ℝ)
    positivity
  · change HasSign .positive ((0 + ((p.b * p.d) + (p.b * p.e * p.g * p.k))))
    suffices hh : HasSign .positive (((p.b * p.d) + (p.b * p.e * p.g * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (((p.b * p.d) + (p.b * p.e * p.g * p.k)) : ℝ)
    positivity
  · change HasSign .unknown ((0 + ((p.e * p.g) + (-1 * p.c * p.d) + (p.b * p.e * p.g * p.j))))
    suffices hh : HasSign .unknown (((p.e * p.g) + (-1 * p.c * p.d) + (p.b * p.e * p.g * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + (p.e + (p.b * p.e * p.j) + (p.c * p.e * p.k))))
    suffices hh : HasSign .positive ((p.e + (p.b * p.e * p.j) + (p.c * p.e * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.e + (p.b * p.e * p.j) + (p.c * p.e * p.k)) : ℝ)
    positivity
  · change HasSign .negative ((0 + ((-1 * p.d) + (-1 * p.e * p.g * p.k))))
    suffices hh : HasSign .negative (((-1 * p.d) + (-1 * p.e * p.g * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.d) + (-1 * p.e * p.g * p.k)) : ℝ) < 0
    have hp : 0 < ((p.d + (p.e * p.g * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns54_0 : Fin 6 → CoefficientSign := ![.negative,.zero,.zero,.unknown,.zero,.zero]

private theorem numeratorCorrect54_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns54_0 j) ((certificate54_0 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.a * p.e * p.g * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.a * p.e * p.g * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.a * p.e * p.g * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k) + (p.a * p.e * p.g * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .unknown (((-1 * p.e * p.f) + (p.c * p.d * p.l) + (-1 * p.e * p.g * p.l) + (-1 * p.b * p.e * p.f * p.j) + (-1 * p.c * p.e * p.f * p.k) + (-1 * p.b * p.e * p.g * p.j * p.l)))
    suffices hh : HasSign .unknown (((-1 * p.e * p.f) + (p.c * p.d * p.l) + (-1 * p.e * p.g * p.l) + (-1 * p.b * p.e * p.f * p.j) + (-1 * p.c * p.e * p.f * p.k) + (-1 * p.b * p.e * p.g * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate54_3 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 54) 3 where
  scale := (1 + (p.b * p.j) + (p.c * p.k))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,(p.i + (p.c * p.i * p.k) + (p.b * p.g * p.h * p.k)),((p.g * p.h) + (p.c * p.i * p.j) + (p.b * p.g * p.h * p.j)),0,(p.h + (p.b * p.h * p.j) + (p.c * p.h * p.k)),((p.i * p.j) + (-1 * p.g * p.h * p.k))]
  numerator := ![((p.a * p.i * p.j) + (-1 * p.a * p.g * p.h * p.k)),0,0,(-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.b * p.g * p.h * p.j * p.l)),0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl

private def rateSigns54_3 : Fin 6 → CoefficientSign := ![.zero,.positive,.positive,.positive,.positive,.unknown]

private theorem rateCorrect54_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns54_3 j) ((certificate54_3 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + (p.i + (p.c * p.i * p.k) + (p.b * p.g * p.h * p.k))))
    suffices hh : HasSign .positive ((p.i + (p.c * p.i * p.k) + (p.b * p.g * p.h * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.i + (p.c * p.i * p.k) + (p.b * p.g * p.h * p.k)) : ℝ)
    positivity
  · change HasSign .positive ((0 + ((p.g * p.h) + (p.c * p.i * p.j) + (p.b * p.g * p.h * p.j))))
    suffices hh : HasSign .positive (((p.g * p.h) + (p.c * p.i * p.j) + (p.b * p.g * p.h * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (((p.g * p.h) + (p.c * p.i * p.j) + (p.b * p.g * p.h * p.j)) : ℝ)
    positivity
  · change HasSign .positive (((1 + (p.b * p.j) + (p.c * p.k)) + 0))
    suffices hh : HasSign .positive ((1 + (p.b * p.j) + (p.c * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.b * p.j) + (p.c * p.k)) : ℝ)
    positivity
  · change HasSign .positive ((0 + (p.h + (p.b * p.h * p.j) + (p.c * p.h * p.k))))
    suffices hh : HasSign .positive ((p.h + (p.b * p.h * p.j) + (p.c * p.h * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.h + (p.b * p.h * p.j) + (p.c * p.h * p.k)) : ℝ)
    positivity
  · change HasSign .unknown ((0 + ((p.i * p.j) + (-1 * p.g * p.h * p.k))))
    suffices hh : HasSign .unknown (((p.i * p.j) + (-1 * p.g * p.h * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial

private def numeratorSigns54_3 : Fin 6 → CoefficientSign := ![.unknown,.zero,.zero,.negative,.zero,.zero]

private theorem numeratorCorrect54_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns54_3 j) ((certificate54_3 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .unknown (((p.a * p.i * p.j) + (-1 * p.a * p.g * p.h * p.k)))
    suffices hh : HasSign .unknown (((p.a * p.i * p.j) + (-1 * p.a * p.g * p.h * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.b * p.g * p.h * p.j * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.b * p.g * p.h * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.b * p.g * p.h * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.b * p.j) + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.b * p.f * p.h * p.j) + (p.c * p.f * p.h * p.k) + (p.c * p.i * p.j * p.l) + (p.b * p.g * p.h * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate55_3 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 55) 3 where
  scale := (1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k) + (p.a * p.e * p.g * p.k))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![((p.a * p.i * p.j) + (-1 * p.a * p.g * p.h * p.k)),(p.i + (p.a * p.d * p.i) + (p.c * p.i * p.k) + (p.b * p.g * p.h * p.k) + (p.a * p.e * p.g * p.i * p.k)),((p.g * p.h) + (p.c * p.i * p.j) + (p.a * p.d * p.g * p.h) + (p.b * p.g * p.h * p.j) + (p.a * p.e * p.g * p.i * p.j)),0,(p.h + (p.a * p.d * p.h) + (p.b * p.h * p.j) + (p.c * p.h * p.k) + (p.a * p.e * p.i * p.j)),((p.i * p.j) + (-1 * p.g * p.h * p.k))]
  numerator := ![0,0,0,(-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.a * p.d * p.g * p.h * p.l) + (-1 * p.a * p.e * p.f * p.i * p.j) + (-1 * p.b * p.g * p.h * p.j * p.l) + (-1 * p.a * p.e * p.g * p.i * p.j * p.l)),0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl

private def rateSigns55_3 : Fin 6 → CoefficientSign := ![.unknown,.positive,.positive,.positive,.positive,.unknown]

private theorem rateCorrect55_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns55_3 j) ((certificate55_3 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .unknown ((0 + ((p.a * p.i * p.j) + (-1 * p.a * p.g * p.h * p.k))))
    suffices hh : HasSign .unknown (((p.a * p.i * p.j) + (-1 * p.a * p.g * p.h * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .positive ((0 + (p.i + (p.a * p.d * p.i) + (p.c * p.i * p.k) + (p.b * p.g * p.h * p.k) + (p.a * p.e * p.g * p.i * p.k))))
    suffices hh : HasSign .positive ((p.i + (p.a * p.d * p.i) + (p.c * p.i * p.k) + (p.b * p.g * p.h * p.k) + (p.a * p.e * p.g * p.i * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.i + (p.a * p.d * p.i) + (p.c * p.i * p.k) + (p.b * p.g * p.h * p.k) + (p.a * p.e * p.g * p.i * p.k)) : ℝ)
    positivity
  · change HasSign .positive ((0 + ((p.g * p.h) + (p.c * p.i * p.j) + (p.a * p.d * p.g * p.h) + (p.b * p.g * p.h * p.j) + (p.a * p.e * p.g * p.i * p.j))))
    suffices hh : HasSign .positive (((p.g * p.h) + (p.c * p.i * p.j) + (p.a * p.d * p.g * p.h) + (p.b * p.g * p.h * p.j) + (p.a * p.e * p.g * p.i * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (((p.g * p.h) + (p.c * p.i * p.j) + (p.a * p.d * p.g * p.h) + (p.b * p.g * p.h * p.j) + (p.a * p.e * p.g * p.i * p.j)) : ℝ)
    positivity
  · change HasSign .positive (((1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k) + (p.a * p.e * p.g * p.k)) + 0))
    suffices hh : HasSign .positive ((1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k) + (p.a * p.e * p.g * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k) + (p.a * p.e * p.g * p.k)) : ℝ)
    positivity
  · change HasSign .positive ((0 + (p.h + (p.a * p.d * p.h) + (p.b * p.h * p.j) + (p.c * p.h * p.k) + (p.a * p.e * p.i * p.j))))
    suffices hh : HasSign .positive ((p.h + (p.a * p.d * p.h) + (p.b * p.h * p.j) + (p.c * p.h * p.k) + (p.a * p.e * p.i * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.h + (p.a * p.d * p.h) + (p.b * p.h * p.j) + (p.c * p.h * p.k) + (p.a * p.e * p.i * p.j)) : ℝ)
    positivity
  · change HasSign .unknown ((0 + ((p.i * p.j) + (-1 * p.g * p.h * p.k))))
    suffices hh : HasSign .unknown (((p.i * p.j) + (-1 * p.g * p.h * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial

private def numeratorSigns55_3 : Fin 6 → CoefficientSign := ![.zero,.zero,.zero,.negative,.zero,.zero]

private theorem numeratorCorrect55_3 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns55_3 j) ((certificate55_3 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.a * p.d * p.g * p.h * p.l) + (-1 * p.a * p.e * p.f * p.i * p.j) + (-1 * p.b * p.g * p.h * p.j * p.l) + (-1 * p.a * p.e * p.g * p.i * p.j * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.a * p.d * p.g * p.h * p.l) + (-1 * p.a * p.e * p.f * p.i * p.j) + (-1 * p.b * p.g * p.h * p.j * p.l) + (-1 * p.a * p.e * p.g * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.a * p.d * p.g * p.h * p.l) + (-1 * p.a * p.e * p.f * p.i * p.j) + (-1 * p.b * p.g * p.h * p.j * p.l) + (-1 * p.a * p.e * p.g * p.i * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.a * p.d * p.f * p.h) + (p.a * p.e * p.g * p.k) + (p.b * p.f * p.h * p.j) + (p.c * p.f * p.h * p.k) + (p.c * p.i * p.j * p.l) + (p.a * p.d * p.g * p.h * p.l) + (p.a * p.e * p.f * p.i * p.j) + (p.b * p.g * p.h * p.j * p.l) + (p.a * p.e * p.g * p.i * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate56_0 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 56) 0 where
  scale := (1 + (p.f * p.h))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,(-1 * p.e * p.f),p.e,((-1 * p.d) + (-1 * p.d * p.f * p.h))]
  numerator := ![(-1 + (-1 * p.a * p.d) + (-1 * p.f * p.h) + (-1 * p.a * p.d * p.f * p.h)),((p.b * p.d) + (-1 * p.e * p.f * p.i) + (p.b * p.d * p.f * p.h)),((p.e * p.g) + (-1 * p.c * p.d) + (-1 * p.c * p.d * p.f * p.h)),0,0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · rfl

private def rateSigns56_0 : Fin 6 → CoefficientSign := ![.positive,.zero,.zero,.negative,.positive,.negative]

private theorem rateCorrect56_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns56_0 j) ((certificate56_0 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive (((1 + (p.f * p.h)) + 0))
    suffices hh : HasSign .positive ((1 + (p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.f * p.h)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.e * p.f)))
    suffices hh : HasSign .negative ((-1 * p.e * p.f)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.e * p.f) : ℝ) < 0
    have hp : 0 < ((p.e * p.f) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((0 + p.e))
    suffices hh : HasSign .positive (p.e) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (p.e : ℝ)
    positivity
  · change HasSign .negative ((0 + ((-1 * p.d) + (-1 * p.d * p.f * p.h))))
    suffices hh : HasSign .negative (((-1 * p.d) + (-1 * p.d * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.d) + (-1 * p.d * p.f * p.h)) : ℝ) < 0
    have hp : 0 < ((p.d + (p.d * p.f * p.h)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns56_0 : Fin 6 → CoefficientSign := ![.negative,.unknown,.unknown,.zero,.zero,.zero]

private theorem numeratorCorrect56_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns56_0 j) ((certificate56_0 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.f * p.h) + (-1 * p.a * p.d * p.f * p.h)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.f * p.h) + (-1 * p.a * p.d * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.f * p.h) + (-1 * p.a * p.d * p.f * p.h)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.f * p.h) + (p.a * p.d * p.f * p.h)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .unknown (((p.b * p.d) + (-1 * p.e * p.f * p.i) + (p.b * p.d * p.f * p.h)))
    suffices hh : HasSign .unknown (((p.b * p.d) + (-1 * p.e * p.f * p.i) + (p.b * p.d * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .unknown (((p.e * p.g) + (-1 * p.c * p.d) + (-1 * p.c * p.d * p.f * p.h)))
    suffices hh : HasSign .unknown (((p.e * p.g) + (-1 * p.c * p.d) + (-1 * p.c * p.d * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate56_1 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 56) 1 where
  scale := (1 + (p.f * p.h))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,0,0,(p.j + (p.f * p.h * p.j))]
  numerator := ![((p.a * p.j) + (p.a * p.f * p.h * p.j)),(-1 + (-1 * p.b * p.j) + (-1 * p.f * p.h) + (-1 * p.b * p.f * p.h * p.j)),((p.c * p.j) + (p.c * p.f * p.h * p.j)),0,0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · rfl

private def rateSigns56_1 : Fin 6 → CoefficientSign := ![.zero,.positive,.zero,.zero,.zero,.positive]

private theorem rateCorrect56_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns56_1 j) ((certificate56_1 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (((1 + (p.f * p.h)) + 0))
    suffices hh : HasSign .positive ((1 + (p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.f * p.h)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive ((0 + (p.j + (p.f * p.h * p.j))))
    suffices hh : HasSign .positive ((p.j + (p.f * p.h * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.j + (p.f * p.h * p.j)) : ℝ)
    positivity

private def numeratorSigns56_1 : Fin 6 → CoefficientSign := ![.positive,.negative,.positive,.zero,.zero,.zero]

private theorem numeratorCorrect56_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns56_1 j) ((certificate56_1 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive (((p.a * p.j) + (p.a * p.f * p.h * p.j)))
    suffices hh : HasSign .positive (((p.a * p.j) + (p.a * p.f * p.h * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (((p.a * p.j) + (p.a * p.f * p.h * p.j)) : ℝ)
    positivity
  · change HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.f * p.h) + (-1 * p.b * p.f * p.h * p.j)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.f * p.h) + (-1 * p.b * p.f * p.h * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.b * p.j) + (-1 * p.f * p.h) + (-1 * p.b * p.f * p.h * p.j)) : ℝ) < 0
    have hp : 0 < ((1 + (p.b * p.j) + (p.f * p.h) + (p.b * p.f * p.h * p.j)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive (((p.c * p.j) + (p.c * p.f * p.h * p.j)))
    suffices hh : HasSign .positive (((p.c * p.j) + (p.c * p.f * p.h * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (((p.c * p.j) + (p.c * p.f * p.h * p.j)) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate56_2 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 56) 2 where
  scale := (1 + (p.f * p.h))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,0,(-1 * p.l),(-1 * p.h * p.l),((-1 * p.k) + (-1 * p.f * p.h * p.k))]
  numerator := ![((-1 * p.a * p.k) + (-1 * p.a * p.f * p.h * p.k)),((p.b * p.k) + (-1 * p.i * p.l) + (p.b * p.f * p.h * p.k)),(-1 + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.c * p.f * p.h * p.k)),0,0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · rfl

private def rateSigns56_2 : Fin 6 → CoefficientSign := ![.zero,.zero,.positive,.negative,.negative,.negative]

private theorem rateCorrect56_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns56_2 j) ((certificate56_2 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (((1 + (p.f * p.h)) + 0))
    suffices hh : HasSign .positive ((1 + (p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.f * p.h)) : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.l)))
    suffices hh : HasSign .negative ((-1 * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.l) : ℝ) < 0
    have hp : 0 < (p.l : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((0 + (-1 * p.h * p.l)))
    suffices hh : HasSign .negative ((-1 * p.h * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.h * p.l) : ℝ) < 0
    have hp : 0 < ((p.h * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((0 + ((-1 * p.k) + (-1 * p.f * p.h * p.k))))
    suffices hh : HasSign .negative (((-1 * p.k) + (-1 * p.f * p.h * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.k) + (-1 * p.f * p.h * p.k)) : ℝ) < 0
    have hp : 0 < ((p.k + (p.f * p.h * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns56_2 : Fin 6 → CoefficientSign := ![.negative,.unknown,.negative,.zero,.zero,.zero]

private theorem numeratorCorrect56_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns56_2 j) ((certificate56_2 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative (((-1 * p.a * p.k) + (-1 * p.a * p.f * p.h * p.k)))
    suffices hh : HasSign .negative (((-1 * p.a * p.k) + (-1 * p.a * p.f * p.h * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.a * p.k) + (-1 * p.a * p.f * p.h * p.k)) : ℝ) < 0
    have hp : 0 < (((p.a * p.k) + (p.a * p.f * p.h * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .unknown (((p.b * p.k) + (-1 * p.i * p.l) + (p.b * p.f * p.h * p.k)))
    suffices hh : HasSign .unknown (((p.b * p.k) + (-1 * p.i * p.l) + (p.b * p.f * p.h * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .negative ((-1 + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.c * p.f * p.h * p.k)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.c * p.f * p.h * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.c * p.f * p.h * p.k)) : ℝ) < 0
    have hp : 0 < ((1 + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.c * p.f * p.h * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate57_1 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 57) 1 where
  scale := (1 + (p.a * p.d) + (p.f * p.h) + (p.a * p.d * p.f * p.h))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![((p.a * p.j) + (p.a * p.f * p.h * p.j)),0,0,(-1 * p.a * p.e * p.f * p.j),(p.a * p.e * p.j),(p.j + (p.f * p.h * p.j))]
  numerator := ![0,(-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.f * p.h) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.a * p.e * p.f * p.i * p.j)),((p.c * p.j) + (p.a * p.e * p.g * p.j) + (p.c * p.f * p.h * p.j)),0,0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · rfl

private def rateSigns57_1 : Fin 6 → CoefficientSign := ![.positive,.positive,.zero,.negative,.positive,.positive]

private theorem rateCorrect57_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns57_1 j) ((certificate57_1 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((0 + ((p.a * p.j) + (p.a * p.f * p.h * p.j))))
    suffices hh : HasSign .positive (((p.a * p.j) + (p.a * p.f * p.h * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (((p.a * p.j) + (p.a * p.f * p.h * p.j)) : ℝ)
    positivity
  · change HasSign .positive (((1 + (p.a * p.d) + (p.f * p.h) + (p.a * p.d * p.f * p.h)) + 0))
    suffices hh : HasSign .positive ((1 + (p.a * p.d) + (p.f * p.h) + (p.a * p.d * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.a * p.d) + (p.f * p.h) + (p.a * p.d * p.f * p.h)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + (-1 * p.a * p.e * p.f * p.j)))
    suffices hh : HasSign .negative ((-1 * p.a * p.e * p.f * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.a * p.e * p.f * p.j) : ℝ) < 0
    have hp : 0 < ((p.a * p.e * p.f * p.j) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((0 + (p.a * p.e * p.j)))
    suffices hh : HasSign .positive ((p.a * p.e * p.j)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.a * p.e * p.j) : ℝ)
    positivity
  · change HasSign .positive ((0 + (p.j + (p.f * p.h * p.j))))
    suffices hh : HasSign .positive ((p.j + (p.f * p.h * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.j + (p.f * p.h * p.j)) : ℝ)
    positivity

private def numeratorSigns57_1 : Fin 6 → CoefficientSign := ![.zero,.negative,.positive,.zero,.zero,.zero]

private theorem numeratorCorrect57_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns57_1 j) ((certificate57_1 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.f * p.h) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.a * p.e * p.f * p.i * p.j)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.f * p.h) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.a * p.e * p.f * p.i * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.f * p.h) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.a * p.e * p.f * p.i * p.j)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.b * p.j) + (p.f * p.h) + (p.a * p.d * p.f * p.h) + (p.b * p.f * p.h * p.j) + (p.a * p.e * p.f * p.i * p.j)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive (((p.c * p.j) + (p.a * p.e * p.g * p.j) + (p.c * p.f * p.h * p.j)))
    suffices hh : HasSign .positive (((p.c * p.j) + (p.a * p.e * p.g * p.j) + (p.c * p.f * p.h * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (((p.c * p.j) + (p.a * p.e * p.g * p.j) + (p.c * p.f * p.h * p.j)) : ℝ)
    positivity
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate57_2 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 57) 2 where
  scale := (1 + (p.a * p.d) + (p.f * p.h) + (p.a * p.d * p.f * p.h))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![((-1 * p.a * p.k) + (-1 * p.a * p.f * p.h * p.k)),0,0,((-1 * p.l) + (-1 * p.a * p.d * p.l) + (p.a * p.e * p.f * p.k)),((-1 * p.h * p.l) + (-1 * p.a * p.e * p.k) + (-1 * p.a * p.d * p.h * p.l)),((-1 * p.k) + (-1 * p.f * p.h * p.k))]
  numerator := ![0,((p.b * p.k) + (-1 * p.i * p.l) + (p.b * p.f * p.h * p.k) + (-1 * p.a * p.d * p.i * p.l) + (p.a * p.e * p.f * p.i * p.k)),(-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.a * p.d * p.g * p.h * p.l)),0,0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · rfl

private def rateSigns57_2 : Fin 6 → CoefficientSign := ![.negative,.zero,.positive,.unknown,.negative,.negative]

private theorem rateCorrect57_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns57_2 j) ((certificate57_2 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((0 + ((-1 * p.a * p.k) + (-1 * p.a * p.f * p.h * p.k))))
    suffices hh : HasSign .negative (((-1 * p.a * p.k) + (-1 * p.a * p.f * p.h * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.a * p.k) + (-1 * p.a * p.f * p.h * p.k)) : ℝ) < 0
    have hp : 0 < (((p.a * p.k) + (p.a * p.f * p.h * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (((1 + (p.a * p.d) + (p.f * p.h) + (p.a * p.d * p.f * p.h)) + 0))
    suffices hh : HasSign .positive ((1 + (p.a * p.d) + (p.f * p.h) + (p.a * p.d * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.a * p.d) + (p.f * p.h) + (p.a * p.d * p.f * p.h)) : ℝ)
    positivity
  · change HasSign .unknown ((0 + ((-1 * p.l) + (-1 * p.a * p.d * p.l) + (p.a * p.e * p.f * p.k))))
    suffices hh : HasSign .unknown (((-1 * p.l) + (-1 * p.a * p.d * p.l) + (p.a * p.e * p.f * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .negative ((0 + ((-1 * p.h * p.l) + (-1 * p.a * p.e * p.k) + (-1 * p.a * p.d * p.h * p.l))))
    suffices hh : HasSign .negative (((-1 * p.h * p.l) + (-1 * p.a * p.e * p.k) + (-1 * p.a * p.d * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.h * p.l) + (-1 * p.a * p.e * p.k) + (-1 * p.a * p.d * p.h * p.l)) : ℝ) < 0
    have hp : 0 < (((p.h * p.l) + (p.a * p.e * p.k) + (p.a * p.d * p.h * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((0 + ((-1 * p.k) + (-1 * p.f * p.h * p.k))))
    suffices hh : HasSign .negative (((-1 * p.k) + (-1 * p.f * p.h * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.k) + (-1 * p.f * p.h * p.k)) : ℝ) < 0
    have hp : 0 < ((p.k + (p.f * p.h * p.k)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns57_2 : Fin 6 → CoefficientSign := ![.zero,.unknown,.negative,.zero,.zero,.zero]

private theorem numeratorCorrect57_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns57_2 j) ((certificate57_2 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .unknown (((p.b * p.k) + (-1 * p.i * p.l) + (p.b * p.f * p.h * p.k) + (-1 * p.a * p.d * p.i * p.l) + (p.a * p.e * p.f * p.i * p.k)))
    suffices hh : HasSign .unknown (((p.b * p.k) + (-1 * p.i * p.l) + (p.b * p.f * p.h * p.k) + (-1 * p.a * p.d * p.i * p.l) + (p.a * p.e * p.f * p.i * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.a * p.d * p.g * p.h * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.a * p.d * p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.a * p.d * p.g * p.h * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.a * p.d * p.f * p.h) + (p.a * p.e * p.g * p.k) + (p.c * p.f * p.h * p.k) + (p.a * p.d * p.g * p.h * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate58_0 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 58) 0 where
  scale := (1 + (p.b * p.j) + (p.f * p.h) + (p.b * p.f * p.h * p.j))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,((p.b * p.d) + (-1 * p.e * p.f * p.i) + (p.b * p.d * p.f * p.h)),0,((-1 * p.e * p.f) + (-1 * p.b * p.e * p.f * p.j)),(p.e + (p.b * p.e * p.j)),((-1 * p.d) + (-1 * p.d * p.f * p.h) + (-1 * p.e * p.f * p.i * p.j))]
  numerator := ![(-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.f * p.h) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.a * p.e * p.f * p.i * p.j)),0,((p.e * p.g) + (-1 * p.c * p.d) + (p.b * p.e * p.g * p.j) + (-1 * p.c * p.d * p.f * p.h) + (-1 * p.c * p.e * p.f * p.i * p.j)),0,0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · rfl

private def rateSigns58_0 : Fin 6 → CoefficientSign := ![.positive,.unknown,.zero,.negative,.positive,.negative]

private theorem rateCorrect58_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns58_0 j) ((certificate58_0 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive (((1 + (p.b * p.j) + (p.f * p.h) + (p.b * p.f * p.h * p.j)) + 0))
    suffices hh : HasSign .positive ((1 + (p.b * p.j) + (p.f * p.h) + (p.b * p.f * p.h * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.b * p.j) + (p.f * p.h) + (p.b * p.f * p.h * p.j)) : ℝ)
    positivity
  · change HasSign .unknown ((0 + ((p.b * p.d) + (-1 * p.e * p.f * p.i) + (p.b * p.d * p.f * p.h))))
    suffices hh : HasSign .unknown (((p.b * p.d) + (-1 * p.e * p.f * p.i) + (p.b * p.d * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((0 + ((-1 * p.e * p.f) + (-1 * p.b * p.e * p.f * p.j))))
    suffices hh : HasSign .negative (((-1 * p.e * p.f) + (-1 * p.b * p.e * p.f * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.e * p.f) + (-1 * p.b * p.e * p.f * p.j)) : ℝ) < 0
    have hp : 0 < (((p.e * p.f) + (p.b * p.e * p.f * p.j)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((0 + (p.e + (p.b * p.e * p.j))))
    suffices hh : HasSign .positive ((p.e + (p.b * p.e * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.e + (p.b * p.e * p.j)) : ℝ)
    positivity
  · change HasSign .negative ((0 + ((-1 * p.d) + (-1 * p.d * p.f * p.h) + (-1 * p.e * p.f * p.i * p.j))))
    suffices hh : HasSign .negative (((-1 * p.d) + (-1 * p.d * p.f * p.h) + (-1 * p.e * p.f * p.i * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.d) + (-1 * p.d * p.f * p.h) + (-1 * p.e * p.f * p.i * p.j)) : ℝ) < 0
    have hp : 0 < ((p.d + (p.d * p.f * p.h) + (p.e * p.f * p.i * p.j)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns58_0 : Fin 6 → CoefficientSign := ![.negative,.zero,.unknown,.zero,.zero,.zero]

private theorem numeratorCorrect58_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns58_0 j) ((certificate58_0 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.f * p.h) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.a * p.e * p.f * p.i * p.j)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.f * p.h) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.a * p.e * p.f * p.i * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.f * p.h) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.a * p.e * p.f * p.i * p.j)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.b * p.j) + (p.f * p.h) + (p.a * p.d * p.f * p.h) + (p.b * p.f * p.h * p.j) + (p.a * p.e * p.f * p.i * p.j)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .unknown (((p.e * p.g) + (-1 * p.c * p.d) + (p.b * p.e * p.g * p.j) + (-1 * p.c * p.d * p.f * p.h) + (-1 * p.c * p.e * p.f * p.i * p.j)))
    suffices hh : HasSign .unknown (((p.e * p.g) + (-1 * p.c * p.d) + (p.b * p.e * p.g * p.j) + (-1 * p.c * p.d * p.f * p.h) + (-1 * p.c * p.e * p.f * p.i * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate58_2 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 58) 2 where
  scale := (1 + (p.b * p.j) + (p.f * p.h) + (p.b * p.f * p.h * p.j))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,((p.b * p.k) + (-1 * p.i * p.l) + (p.b * p.f * p.h * p.k)),0,((-1 * p.l) + (-1 * p.b * p.j * p.l)),((-1 * p.h * p.l) + (-1 * p.b * p.h * p.j * p.l)),((-1 * p.k) + (-1 * p.f * p.h * p.k) + (-1 * p.i * p.j * p.l))]
  numerator := ![((-1 * p.a * p.k) + (-1 * p.a * p.f * p.h * p.k) + (-1 * p.a * p.i * p.j * p.l)),0,(-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.b * p.g * p.h * p.j * p.l)),0,0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · rfl

private def rateSigns58_2 : Fin 6 → CoefficientSign := ![.zero,.unknown,.positive,.negative,.negative,.negative]

private theorem rateCorrect58_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns58_2 j) ((certificate58_2 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .unknown ((0 + ((p.b * p.k) + (-1 * p.i * p.l) + (p.b * p.f * p.h * p.k))))
    suffices hh : HasSign .unknown (((p.b * p.k) + (-1 * p.i * p.l) + (p.b * p.f * p.h * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .positive (((1 + (p.b * p.j) + (p.f * p.h) + (p.b * p.f * p.h * p.j)) + 0))
    suffices hh : HasSign .positive ((1 + (p.b * p.j) + (p.f * p.h) + (p.b * p.f * p.h * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.b * p.j) + (p.f * p.h) + (p.b * p.f * p.h * p.j)) : ℝ)
    positivity
  · change HasSign .negative ((0 + ((-1 * p.l) + (-1 * p.b * p.j * p.l))))
    suffices hh : HasSign .negative (((-1 * p.l) + (-1 * p.b * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.l) + (-1 * p.b * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((p.l + (p.b * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((0 + ((-1 * p.h * p.l) + (-1 * p.b * p.h * p.j * p.l))))
    suffices hh : HasSign .negative (((-1 * p.h * p.l) + (-1 * p.b * p.h * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.h * p.l) + (-1 * p.b * p.h * p.j * p.l)) : ℝ) < 0
    have hp : 0 < (((p.h * p.l) + (p.b * p.h * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((0 + ((-1 * p.k) + (-1 * p.f * p.h * p.k) + (-1 * p.i * p.j * p.l))))
    suffices hh : HasSign .negative (((-1 * p.k) + (-1 * p.f * p.h * p.k) + (-1 * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.k) + (-1 * p.f * p.h * p.k) + (-1 * p.i * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((p.k + (p.f * p.h * p.k) + (p.i * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns58_2 : Fin 6 → CoefficientSign := ![.negative,.zero,.negative,.zero,.zero,.zero]

private theorem numeratorCorrect58_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns58_2 j) ((certificate58_2 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative (((-1 * p.a * p.k) + (-1 * p.a * p.f * p.h * p.k) + (-1 * p.a * p.i * p.j * p.l)))
    suffices hh : HasSign .negative (((-1 * p.a * p.k) + (-1 * p.a * p.f * p.h * p.k) + (-1 * p.a * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.a * p.k) + (-1 * p.a * p.f * p.h * p.k) + (-1 * p.a * p.i * p.j * p.l)) : ℝ) < 0
    have hp : 0 < (((p.a * p.k) + (p.a * p.f * p.h * p.k) + (p.a * p.i * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.b * p.g * p.h * p.j * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.b * p.g * p.h * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.b * p.g * p.h * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.b * p.j) + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.b * p.f * p.h * p.j) + (p.c * p.f * p.h * p.k) + (p.c * p.i * p.j * p.l) + (p.b * p.g * p.h * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate59_2 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 59) 2 where
  scale := (1 + (p.a * p.d) + (p.b * p.j) + (p.f * p.h) + (p.a * p.d * p.f * p.h) + (p.b * p.f * p.h * p.j) + (p.a * p.e * p.f * p.i * p.j))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![((-1 * p.a * p.k) + (-1 * p.a * p.f * p.h * p.k) + (-1 * p.a * p.i * p.j * p.l)),((p.b * p.k) + (-1 * p.i * p.l) + (p.b * p.f * p.h * p.k) + (-1 * p.a * p.d * p.i * p.l) + (p.a * p.e * p.f * p.i * p.k)),0,((-1 * p.l) + (-1 * p.a * p.d * p.l) + (-1 * p.b * p.j * p.l) + (p.a * p.e * p.f * p.k)),((-1 * p.h * p.l) + (-1 * p.a * p.e * p.k) + (-1 * p.a * p.d * p.h * p.l) + (-1 * p.b * p.h * p.j * p.l) + (-1 * p.a * p.e * p.i * p.j * p.l)),((-1 * p.k) + (-1 * p.f * p.h * p.k) + (-1 * p.i * p.j * p.l))]
  numerator := ![0,0,(-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.a * p.d * p.g * p.h * p.l) + (-1 * p.a * p.e * p.f * p.i * p.j) + (-1 * p.b * p.g * p.h * p.j * p.l) + (-1 * p.a * p.e * p.g * p.i * p.j * p.l)),0,0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · rfl

private def rateSigns59_2 : Fin 6 → CoefficientSign := ![.negative,.unknown,.positive,.unknown,.negative,.negative]

private theorem rateCorrect59_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns59_2 j) ((certificate59_2 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((0 + ((-1 * p.a * p.k) + (-1 * p.a * p.f * p.h * p.k) + (-1 * p.a * p.i * p.j * p.l))))
    suffices hh : HasSign .negative (((-1 * p.a * p.k) + (-1 * p.a * p.f * p.h * p.k) + (-1 * p.a * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.a * p.k) + (-1 * p.a * p.f * p.h * p.k) + (-1 * p.a * p.i * p.j * p.l)) : ℝ) < 0
    have hp : 0 < (((p.a * p.k) + (p.a * p.f * p.h * p.k) + (p.a * p.i * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .unknown ((0 + ((p.b * p.k) + (-1 * p.i * p.l) + (p.b * p.f * p.h * p.k) + (-1 * p.a * p.d * p.i * p.l) + (p.a * p.e * p.f * p.i * p.k))))
    suffices hh : HasSign .unknown (((p.b * p.k) + (-1 * p.i * p.l) + (p.b * p.f * p.h * p.k) + (-1 * p.a * p.d * p.i * p.l) + (p.a * p.e * p.f * p.i * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .positive (((1 + (p.a * p.d) + (p.b * p.j) + (p.f * p.h) + (p.a * p.d * p.f * p.h) + (p.b * p.f * p.h * p.j) + (p.a * p.e * p.f * p.i * p.j)) + 0))
    suffices hh : HasSign .positive ((1 + (p.a * p.d) + (p.b * p.j) + (p.f * p.h) + (p.a * p.d * p.f * p.h) + (p.b * p.f * p.h * p.j) + (p.a * p.e * p.f * p.i * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.a * p.d) + (p.b * p.j) + (p.f * p.h) + (p.a * p.d * p.f * p.h) + (p.b * p.f * p.h * p.j) + (p.a * p.e * p.f * p.i * p.j)) : ℝ)
    positivity
  · change HasSign .unknown ((0 + ((-1 * p.l) + (-1 * p.a * p.d * p.l) + (-1 * p.b * p.j * p.l) + (p.a * p.e * p.f * p.k))))
    suffices hh : HasSign .unknown (((-1 * p.l) + (-1 * p.a * p.d * p.l) + (-1 * p.b * p.j * p.l) + (p.a * p.e * p.f * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .negative ((0 + ((-1 * p.h * p.l) + (-1 * p.a * p.e * p.k) + (-1 * p.a * p.d * p.h * p.l) + (-1 * p.b * p.h * p.j * p.l) + (-1 * p.a * p.e * p.i * p.j * p.l))))
    suffices hh : HasSign .negative (((-1 * p.h * p.l) + (-1 * p.a * p.e * p.k) + (-1 * p.a * p.d * p.h * p.l) + (-1 * p.b * p.h * p.j * p.l) + (-1 * p.a * p.e * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.h * p.l) + (-1 * p.a * p.e * p.k) + (-1 * p.a * p.d * p.h * p.l) + (-1 * p.b * p.h * p.j * p.l) + (-1 * p.a * p.e * p.i * p.j * p.l)) : ℝ) < 0
    have hp : 0 < (((p.h * p.l) + (p.a * p.e * p.k) + (p.a * p.d * p.h * p.l) + (p.b * p.h * p.j * p.l) + (p.a * p.e * p.i * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((0 + ((-1 * p.k) + (-1 * p.f * p.h * p.k) + (-1 * p.i * p.j * p.l))))
    suffices hh : HasSign .negative (((-1 * p.k) + (-1 * p.f * p.h * p.k) + (-1 * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.k) + (-1 * p.f * p.h * p.k) + (-1 * p.i * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((p.k + (p.f * p.h * p.k) + (p.i * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns59_2 : Fin 6 → CoefficientSign := ![.zero,.zero,.negative,.zero,.zero,.zero]

private theorem numeratorCorrect59_2 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns59_2 j) ((certificate59_2 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.a * p.d * p.g * p.h * p.l) + (-1 * p.a * p.e * p.f * p.i * p.j) + (-1 * p.b * p.g * p.h * p.j * p.l) + (-1 * p.a * p.e * p.g * p.i * p.j * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.a * p.d * p.g * p.h * p.l) + (-1 * p.a * p.e * p.f * p.i * p.j) + (-1 * p.b * p.g * p.h * p.j * p.l) + (-1 * p.a * p.e * p.g * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.a * p.d * p.g * p.h * p.l) + (-1 * p.a * p.e * p.f * p.i * p.j) + (-1 * p.b * p.g * p.h * p.j * p.l) + (-1 * p.a * p.e * p.g * p.i * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.a * p.d * p.f * p.h) + (p.a * p.e * p.g * p.k) + (p.b * p.f * p.h * p.j) + (p.c * p.f * p.h * p.k) + (p.c * p.i * p.j * p.l) + (p.a * p.d * p.g * p.h * p.l) + (p.a * p.e * p.f * p.i * p.j) + (p.b * p.g * p.h * p.j * p.l) + (p.a * p.e * p.g * p.i * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate60_0 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 60) 0 where
  scale := (1 + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.c * p.f * p.h * p.k))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,((p.e * p.g) + (-1 * p.c * p.d) + (-1 * p.c * p.d * p.f * p.h)),((-1 * p.e * p.f) + (p.c * p.d * p.l) + (-1 * p.e * p.g * p.l) + (-1 * p.c * p.e * p.f * p.k)),(p.e + (p.c * p.e * p.k) + (p.c * p.d * p.h * p.l)),((-1 * p.d) + (-1 * p.d * p.f * p.h) + (-1 * p.e * p.g * p.k) + (-1 * p.d * p.g * p.h * p.l))]
  numerator := ![(-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.a * p.d * p.g * p.h * p.l)),((p.b * p.d) + (-1 * p.e * p.f * p.i) + (p.b * p.d * p.f * p.h) + (p.b * p.e * p.g * p.k) + (p.c * p.d * p.i * p.l) + (-1 * p.e * p.g * p.i * p.l) + (p.b * p.d * p.g * p.h * p.l) + (-1 * p.c * p.e * p.f * p.i * p.k)),0,0,0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · rfl
    · rfl

private def rateSigns60_0 : Fin 6 → CoefficientSign := ![.positive,.zero,.unknown,.unknown,.positive,.negative]

private theorem rateCorrect60_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns60_0 j) ((certificate60_0 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive (((1 + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.c * p.f * p.h * p.k)) + 0))
    suffices hh : HasSign .positive ((1 + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.c * p.f * p.h * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.c * p.f * p.h * p.k)) : ℝ)
    positivity
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .unknown ((0 + ((p.e * p.g) + (-1 * p.c * p.d) + (-1 * p.c * p.d * p.f * p.h))))
    suffices hh : HasSign .unknown (((p.e * p.g) + (-1 * p.c * p.d) + (-1 * p.c * p.d * p.f * p.h))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .unknown ((0 + ((-1 * p.e * p.f) + (p.c * p.d * p.l) + (-1 * p.e * p.g * p.l) + (-1 * p.c * p.e * p.f * p.k))))
    suffices hh : HasSign .unknown (((-1 * p.e * p.f) + (p.c * p.d * p.l) + (-1 * p.e * p.g * p.l) + (-1 * p.c * p.e * p.f * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .positive ((0 + (p.e + (p.c * p.e * p.k) + (p.c * p.d * p.h * p.l))))
    suffices hh : HasSign .positive ((p.e + (p.c * p.e * p.k) + (p.c * p.d * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.e + (p.c * p.e * p.k) + (p.c * p.d * p.h * p.l)) : ℝ)
    positivity
  · change HasSign .negative ((0 + ((-1 * p.d) + (-1 * p.d * p.f * p.h) + (-1 * p.e * p.g * p.k) + (-1 * p.d * p.g * p.h * p.l))))
    suffices hh : HasSign .negative (((-1 * p.d) + (-1 * p.d * p.f * p.h) + (-1 * p.e * p.g * p.k) + (-1 * p.d * p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.d) + (-1 * p.d * p.f * p.h) + (-1 * p.e * p.g * p.k) + (-1 * p.d * p.g * p.h * p.l)) : ℝ) < 0
    have hp : 0 < ((p.d + (p.d * p.f * p.h) + (p.e * p.g * p.k) + (p.d * p.g * p.h * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns60_0 : Fin 6 → CoefficientSign := ![.negative,.unknown,.zero,.zero,.zero,.zero]

private theorem numeratorCorrect60_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns60_0 j) ((certificate60_0 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.a * p.d * p.g * p.h * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.a * p.d * p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.a * p.d * p.g * p.h * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.a * p.d * p.f * p.h) + (p.a * p.e * p.g * p.k) + (p.c * p.f * p.h * p.k) + (p.a * p.d * p.g * p.h * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .unknown (((p.b * p.d) + (-1 * p.e * p.f * p.i) + (p.b * p.d * p.f * p.h) + (p.b * p.e * p.g * p.k) + (p.c * p.d * p.i * p.l) + (-1 * p.e * p.g * p.i * p.l) + (p.b * p.d * p.g * p.h * p.l) + (-1 * p.c * p.e * p.f * p.i * p.k)))
    suffices hh : HasSign .unknown (((p.b * p.d) + (-1 * p.e * p.f * p.i) + (p.b * p.d * p.f * p.h) + (p.b * p.e * p.g * p.k) + (p.c * p.d * p.i * p.l) + (-1 * p.e * p.g * p.i * p.l) + (p.b * p.d * p.g * p.h * p.l) + (-1 * p.c * p.e * p.f * p.i * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate60_1 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 60) 1 where
  scale := (1 + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.c * p.f * p.h * p.k))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,0,((p.c * p.j) + (p.c * p.f * p.h * p.j)),(-1 * p.c * p.j * p.l),(-1 * p.c * p.h * p.j * p.l),(p.j + (p.f * p.h * p.j) + (p.g * p.h * p.j * p.l))]
  numerator := ![((p.a * p.j) + (p.a * p.f * p.h * p.j) + (p.a * p.g * p.h * p.j * p.l)),(-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.b * p.g * p.h * p.j * p.l)),0,0,0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · rfl
    · rfl

private def rateSigns60_1 : Fin 6 → CoefficientSign := ![.zero,.positive,.positive,.negative,.negative,.positive]

private theorem rateCorrect60_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns60_1 j) ((certificate60_1 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero ((0 + 0))
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .positive (((1 + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.c * p.f * p.h * p.k)) + 0))
    suffices hh : HasSign .positive ((1 + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.c * p.f * p.h * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.c * p.f * p.h * p.k)) : ℝ)
    positivity
  · change HasSign .positive ((0 + ((p.c * p.j) + (p.c * p.f * p.h * p.j))))
    suffices hh : HasSign .positive (((p.c * p.j) + (p.c * p.f * p.h * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (((p.c * p.j) + (p.c * p.f * p.h * p.j)) : ℝ)
    positivity
  · change HasSign .negative ((0 + (-1 * p.c * p.j * p.l)))
    suffices hh : HasSign .negative ((-1 * p.c * p.j * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.c * p.j * p.l) : ℝ) < 0
    have hp : 0 < ((p.c * p.j * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .negative ((0 + (-1 * p.c * p.h * p.j * p.l)))
    suffices hh : HasSign .negative ((-1 * p.c * p.h * p.j * p.l)) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 * p.c * p.h * p.j * p.l) : ℝ) < 0
    have hp : 0 < ((p.c * p.h * p.j * p.l) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .positive ((0 + (p.j + (p.f * p.h * p.j) + (p.g * p.h * p.j * p.l))))
    suffices hh : HasSign .positive ((p.j + (p.f * p.h * p.j) + (p.g * p.h * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.j + (p.f * p.h * p.j) + (p.g * p.h * p.j * p.l)) : ℝ)
    positivity

private def numeratorSigns60_1 : Fin 6 → CoefficientSign := ![.positive,.negative,.zero,.zero,.zero,.zero]

private theorem numeratorCorrect60_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns60_1 j) ((certificate60_1 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive (((p.a * p.j) + (p.a * p.f * p.h * p.j) + (p.a * p.g * p.h * p.j * p.l)))
    suffices hh : HasSign .positive (((p.a * p.j) + (p.a * p.f * p.h * p.j) + (p.a * p.g * p.h * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (((p.a * p.j) + (p.a * p.f * p.h * p.j) + (p.a * p.g * p.h * p.j * p.l)) : ℝ)
    positivity
  · change HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.b * p.g * p.h * p.j * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.b * p.g * p.h * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.b * p.g * p.h * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.b * p.j) + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.b * p.f * p.h * p.j) + (p.c * p.f * p.h * p.k) + (p.c * p.i * p.j * p.l) + (p.b * p.g * p.h * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate61_1 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 61) 1 where
  scale := (1 + (p.a * p.d) + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.a * p.d * p.f * p.h) + (p.a * p.e * p.g * p.k) + (p.c * p.f * p.h * p.k) + (p.a * p.d * p.g * p.h * p.l))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![((p.a * p.j) + (p.a * p.f * p.h * p.j) + (p.a * p.g * p.h * p.j * p.l)),0,((p.c * p.j) + (p.a * p.e * p.g * p.j) + (p.c * p.f * p.h * p.j)),((-1 * p.c * p.j * p.l) + (-1 * p.a * p.e * p.f * p.j) + (-1 * p.a * p.e * p.g * p.j * p.l)),((p.a * p.e * p.j) + (-1 * p.c * p.h * p.j * p.l)),(p.j + (p.f * p.h * p.j) + (p.g * p.h * p.j * p.l))]
  numerator := ![0,(-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.a * p.d * p.g * p.h * p.l) + (-1 * p.a * p.e * p.f * p.i * p.j) + (-1 * p.b * p.g * p.h * p.j * p.l) + (-1 * p.a * p.e * p.g * p.i * p.j * p.l)),0,0,0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · exact False.elim (hj (by decide))
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · rfl
    · rfl

private def rateSigns61_1 : Fin 6 → CoefficientSign := ![.positive,.positive,.positive,.negative,.unknown,.positive]

private theorem rateCorrect61_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns61_1 j) ((certificate61_1 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive ((0 + ((p.a * p.j) + (p.a * p.f * p.h * p.j) + (p.a * p.g * p.h * p.j * p.l))))
    suffices hh : HasSign .positive (((p.a * p.j) + (p.a * p.f * p.h * p.j) + (p.a * p.g * p.h * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (((p.a * p.j) + (p.a * p.f * p.h * p.j) + (p.a * p.g * p.h * p.j * p.l)) : ℝ)
    positivity
  · change HasSign .positive (((1 + (p.a * p.d) + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.a * p.d * p.f * p.h) + (p.a * p.e * p.g * p.k) + (p.c * p.f * p.h * p.k) + (p.a * p.d * p.g * p.h * p.l)) + 0))
    suffices hh : HasSign .positive ((1 + (p.a * p.d) + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.a * p.d * p.f * p.h) + (p.a * p.e * p.g * p.k) + (p.c * p.f * p.h * p.k) + (p.a * p.d * p.g * p.h * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.a * p.d) + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.a * p.d * p.f * p.h) + (p.a * p.e * p.g * p.k) + (p.c * p.f * p.h * p.k) + (p.a * p.d * p.g * p.h * p.l)) : ℝ)
    positivity
  · change HasSign .positive ((0 + ((p.c * p.j) + (p.a * p.e * p.g * p.j) + (p.c * p.f * p.h * p.j))))
    suffices hh : HasSign .positive (((p.c * p.j) + (p.a * p.e * p.g * p.j) + (p.c * p.f * p.h * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < (((p.c * p.j) + (p.a * p.e * p.g * p.j) + (p.c * p.f * p.h * p.j)) : ℝ)
    positivity
  · change HasSign .negative ((0 + ((-1 * p.c * p.j * p.l) + (-1 * p.a * p.e * p.f * p.j) + (-1 * p.a * p.e * p.g * p.j * p.l))))
    suffices hh : HasSign .negative (((-1 * p.c * p.j * p.l) + (-1 * p.a * p.e * p.f * p.j) + (-1 * p.a * p.e * p.g * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.c * p.j * p.l) + (-1 * p.a * p.e * p.f * p.j) + (-1 * p.a * p.e * p.g * p.j * p.l)) : ℝ) < 0
    have hp : 0 < (((p.c * p.j * p.l) + (p.a * p.e * p.f * p.j) + (p.a * p.e * p.g * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .unknown ((0 + ((p.a * p.e * p.j) + (-1 * p.c * p.h * p.j * p.l))))
    suffices hh : HasSign .unknown (((p.a * p.e * p.j) + (-1 * p.c * p.h * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .positive ((0 + (p.j + (p.f * p.h * p.j) + (p.g * p.h * p.j * p.l))))
    suffices hh : HasSign .positive ((p.j + (p.f * p.h * p.j) + (p.g * p.h * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.j + (p.f * p.h * p.j) + (p.g * p.h * p.j * p.l)) : ℝ)
    positivity

private def numeratorSigns61_1 : Fin 6 → CoefficientSign := ![.zero,.negative,.zero,.zero,.zero,.zero]

private theorem numeratorCorrect61_1 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns61_1 j) ((certificate61_1 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.a * p.d * p.g * p.h * p.l) + (-1 * p.a * p.e * p.f * p.i * p.j) + (-1 * p.b * p.g * p.h * p.j * p.l) + (-1 * p.a * p.e * p.g * p.i * p.j * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.a * p.d * p.g * p.h * p.l) + (-1 * p.a * p.e * p.f * p.i * p.j) + (-1 * p.b * p.g * p.h * p.j * p.l) + (-1 * p.a * p.e * p.g * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.a * p.d * p.g * p.h * p.l) + (-1 * p.a * p.e * p.f * p.i * p.j) + (-1 * p.b * p.g * p.h * p.j * p.l) + (-1 * p.a * p.e * p.g * p.i * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.a * p.d * p.f * p.h) + (p.a * p.e * p.g * p.k) + (p.b * p.f * p.h * p.j) + (p.c * p.f * p.h * p.k) + (p.c * p.i * p.j * p.l) + (p.a * p.d * p.g * p.h * p.l) + (p.a * p.e * p.f * p.i * p.j) + (p.b * p.g * p.h * p.j * p.l) + (p.a * p.e * p.g * p.i * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

private def certificate62_0 (p : Parameters) (hp : Positive p) :
    Certificate (literal p) (maskFace 62) 0 where
  scale := (1 + (p.b * p.j) + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.b * p.f * p.h * p.j) + (p.c * p.f * p.h * p.k) + (p.c * p.i * p.j * p.l) + (p.b * p.g * p.h * p.j * p.l))
  scale_positive := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  weights := ![0,((p.b * p.d) + (-1 * p.e * p.f * p.i) + (p.b * p.d * p.f * p.h) + (p.b * p.e * p.g * p.k) + (p.c * p.d * p.i * p.l) + (-1 * p.e * p.g * p.i * p.l) + (p.b * p.d * p.g * p.h * p.l) + (-1 * p.c * p.e * p.f * p.i * p.k)),((p.e * p.g) + (-1 * p.c * p.d) + (p.b * p.e * p.g * p.j) + (-1 * p.c * p.d * p.f * p.h) + (-1 * p.c * p.e * p.f * p.i * p.j)),((-1 * p.e * p.f) + (p.c * p.d * p.l) + (-1 * p.e * p.g * p.l) + (-1 * p.b * p.e * p.f * p.j) + (-1 * p.c * p.e * p.f * p.k) + (-1 * p.b * p.e * p.g * p.j * p.l)),(p.e + (p.b * p.e * p.j) + (p.c * p.e * p.k) + (p.c * p.d * p.h * p.l) + (p.c * p.e * p.i * p.j * p.l)),((-1 * p.d) + (-1 * p.d * p.f * p.h) + (-1 * p.e * p.g * p.k) + (-1 * p.d * p.g * p.h * p.l) + (-1 * p.e * p.f * p.i * p.j) + (-1 * p.e * p.g * p.i * p.j * p.l))]
  numerator := ![(-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.a * p.d * p.g * p.h * p.l) + (-1 * p.a * p.e * p.f * p.i * p.j) + (-1 * p.b * p.g * p.h * p.j * p.l) + (-1 * p.a * p.e * p.g * p.i * p.j * p.l)),0,0,0,0,0]
  weights_absent := by
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
    · exact False.elim (hj (by decide))
  row_identity := by
    intro j
    fin_cases j <;> simp [literal,Fin.sum_univ_succ] <;> ring
  numerator_resident := by
    intro j hj
    fin_cases j
    · exact False.elim ((by decide : ¬ _ ) hj)
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl

private def rateSigns62_0 : Fin 6 → CoefficientSign := ![.positive,.unknown,.unknown,.unknown,.positive,.negative]

private theorem rateCorrect62_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (rateSigns62_0 j) ((certificate62_0 p hp).rateCoefficient j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .positive (((1 + (p.b * p.j) + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.b * p.f * p.h * p.j) + (p.c * p.f * p.h * p.k) + (p.c * p.i * p.j * p.l) + (p.b * p.g * p.h * p.j * p.l)) + 0))
    suffices hh : HasSign .positive ((1 + (p.b * p.j) + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.b * p.f * p.h * p.j) + (p.c * p.f * p.h * p.k) + (p.c * p.i * p.j * p.l) + (p.b * p.g * p.h * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((1 + (p.b * p.j) + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.b * p.f * p.h * p.j) + (p.c * p.f * p.h * p.k) + (p.c * p.i * p.j * p.l) + (p.b * p.g * p.h * p.j * p.l)) : ℝ)
    positivity
  · change HasSign .unknown ((0 + ((p.b * p.d) + (-1 * p.e * p.f * p.i) + (p.b * p.d * p.f * p.h) + (p.b * p.e * p.g * p.k) + (p.c * p.d * p.i * p.l) + (-1 * p.e * p.g * p.i * p.l) + (p.b * p.d * p.g * p.h * p.l) + (-1 * p.c * p.e * p.f * p.i * p.k))))
    suffices hh : HasSign .unknown (((p.b * p.d) + (-1 * p.e * p.f * p.i) + (p.b * p.d * p.f * p.h) + (p.b * p.e * p.g * p.k) + (p.c * p.d * p.i * p.l) + (-1 * p.e * p.g * p.i * p.l) + (p.b * p.d * p.g * p.h * p.l) + (-1 * p.c * p.e * p.f * p.i * p.k))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .unknown ((0 + ((p.e * p.g) + (-1 * p.c * p.d) + (p.b * p.e * p.g * p.j) + (-1 * p.c * p.d * p.f * p.h) + (-1 * p.c * p.e * p.f * p.i * p.j))))
    suffices hh : HasSign .unknown (((p.e * p.g) + (-1 * p.c * p.d) + (p.b * p.e * p.g * p.j) + (-1 * p.c * p.d * p.f * p.h) + (-1 * p.c * p.e * p.f * p.i * p.j))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .unknown ((0 + ((-1 * p.e * p.f) + (p.c * p.d * p.l) + (-1 * p.e * p.g * p.l) + (-1 * p.b * p.e * p.f * p.j) + (-1 * p.c * p.e * p.f * p.k) + (-1 * p.b * p.e * p.g * p.j * p.l))))
    suffices hh : HasSign .unknown (((-1 * p.e * p.f) + (p.c * p.d * p.l) + (-1 * p.e * p.g * p.l) + (-1 * p.b * p.e * p.f * p.j) + (-1 * p.c * p.e * p.f * p.k) + (-1 * p.b * p.e * p.g * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    trivial
  · change HasSign .positive ((0 + (p.e + (p.b * p.e * p.j) + (p.c * p.e * p.k) + (p.c * p.d * p.h * p.l) + (p.c * p.e * p.i * p.j * p.l))))
    suffices hh : HasSign .positive ((p.e + (p.b * p.e * p.j) + (p.c * p.e * p.k) + (p.c * p.d * p.h * p.l) + (p.c * p.e * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change 0 < ((p.e + (p.b * p.e * p.j) + (p.c * p.e * p.k) + (p.c * p.d * p.h * p.l) + (p.c * p.e * p.i * p.j * p.l)) : ℝ)
    positivity
  · change HasSign .negative ((0 + ((-1 * p.d) + (-1 * p.d * p.f * p.h) + (-1 * p.e * p.g * p.k) + (-1 * p.d * p.g * p.h * p.l) + (-1 * p.e * p.f * p.i * p.j) + (-1 * p.e * p.g * p.i * p.j * p.l))))
    suffices hh : HasSign .negative (((-1 * p.d) + (-1 * p.d * p.f * p.h) + (-1 * p.e * p.g * p.k) + (-1 * p.d * p.g * p.h * p.l) + (-1 * p.e * p.f * p.i * p.j) + (-1 * p.e * p.g * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (((-1 * p.d) + (-1 * p.d * p.f * p.h) + (-1 * p.e * p.g * p.k) + (-1 * p.d * p.g * p.h * p.l) + (-1 * p.e * p.f * p.i * p.j) + (-1 * p.e * p.g * p.i * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((p.d + (p.d * p.f * p.h) + (p.e * p.g * p.k) + (p.d * p.g * p.h * p.l) + (p.e * p.f * p.i * p.j) + (p.e * p.g * p.i * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring

private def numeratorSigns62_0 : Fin 6 → CoefficientSign := ![.negative,.zero,.zero,.zero,.zero,.zero]

private theorem numeratorCorrect62_0 (p : Parameters) (hp : Positive p) :
    ∀ j, HasSign (numeratorSigns62_0 j) ((certificate62_0 p hp).numerator j) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  intro j
  fin_cases j
  · change HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.a * p.d * p.g * p.h * p.l) + (-1 * p.a * p.e * p.f * p.i * p.j) + (-1 * p.b * p.g * p.h * p.j * p.l) + (-1 * p.a * p.e * p.g * p.i * p.j * p.l)))
    suffices hh : HasSign .negative ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.a * p.d * p.g * p.h * p.l) + (-1 * p.a * p.e * p.f * p.i * p.j) + (-1 * p.b * p.g * p.h * p.j * p.l) + (-1 * p.a * p.e * p.g * p.i * p.j * p.l))) from by simpa only [HasSign,zero_add,add_zero] using hh
    change ((-1 + (-1 * p.a * p.d) + (-1 * p.b * p.j) + (-1 * p.c * p.k) + (-1 * p.f * p.h) + (-1 * p.g * p.h * p.l) + (-1 * p.a * p.d * p.f * p.h) + (-1 * p.a * p.e * p.g * p.k) + (-1 * p.b * p.f * p.h * p.j) + (-1 * p.c * p.f * p.h * p.k) + (-1 * p.c * p.i * p.j * p.l) + (-1 * p.a * p.d * p.g * p.h * p.l) + (-1 * p.a * p.e * p.f * p.i * p.j) + (-1 * p.b * p.g * p.h * p.j * p.l) + (-1 * p.a * p.e * p.g * p.i * p.j * p.l)) : ℝ) < 0
    have hp : 0 < ((1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.a * p.d * p.f * p.h) + (p.a * p.e * p.g * p.k) + (p.b * p.f * p.h * p.j) + (p.c * p.f * p.h * p.k) + (p.c * p.i * p.j * p.l) + (p.a * p.d * p.g * p.h * p.l) + (p.a * p.e * p.f * p.i * p.j) + (p.b * p.g * p.h * p.j * p.l) + (p.a * p.e * p.g * p.i * p.j * p.l)) : ℝ) := by positivity
    convert neg_lt_zero.mpr hp using 1
    ring
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl
  · change HasSign .zero (0)
    suffices hh : HasSign .zero (0) from by simpa only [HasSign,zero_add,add_zero] using hh
    change (0:ℝ) = 0
    rfl

def rowMask : Fin 192 → Nat := ![0,0,0,0,0,0,1,1,1,1,1,2,2,2,2,2,3,3,3,3,4,4,4,4,4,5,5,5,5,6,6,6,6,7,7,7,8,8,8,8,8,9,9,9,9,10,10,10,10,11,11,11,12,12,12,12,13,13,13,14,14,14,15,15,16,16,16,16,16,17,17,17,17,18,18,18,18,19,19,19,20,20,20,20,21,21,21,22,22,22,23,23,24,24,24,24,25,25,25,26,26,26,27,27,28,28,28,29,29,30,30,31,32,32,32,32,32,33,33,33,33,34,34,34,34,35,35,35,36,36,36,36,37,37,37,38,38,38,39,39,40,40,40,40,41,41,41,42,42,42,43,43,44,44,44,45,45,46,46,47,48,48,48,48,49,49,49,50,50,50,51,51,52,52,52,53,53,54,54,55,56,56,56,57,57,58,58,59,60,60,61,62]
def rowSpecies : Fin 192 → Fin 6 := ![0,1,2,3,4,5,1,2,3,4,5,0,2,3,4,5,2,3,4,5,0,1,3,4,5,1,3,4,5,0,3,4,5,3,4,5,0,1,2,4,5,1,2,4,5,0,2,4,5,2,4,5,0,1,4,5,1,4,5,0,4,5,4,5,0,1,2,3,5,1,2,3,5,0,2,3,5,2,3,5,0,1,3,5,1,3,5,0,3,5,3,5,0,1,2,5,1,2,5,0,2,5,2,5,0,1,5,1,5,0,5,5,0,1,2,3,4,1,2,3,4,0,2,3,4,2,3,4,0,1,3,4,1,3,4,0,3,4,3,4,0,1,2,4,1,2,4,0,2,4,2,4,0,1,4,1,4,0,4,4,0,1,2,3,1,2,3,0,2,3,2,3,0,1,3,1,3,0,3,3,0,1,2,1,2,0,2,2,0,1,1,0]
def rateSigns : Fin 192 → Fin 6 → CoefficientSign := ![rateSigns0_0,rateSigns0_1,rateSigns0_2,rateSigns0_3,rateSigns0_4,rateSigns0_5,rateSigns1_1,rateSigns1_2,rateSigns1_3,rateSigns1_4,rateSigns1_5,rateSigns2_0,rateSigns2_2,rateSigns2_3,rateSigns2_4,rateSigns2_5,rateSigns3_2,rateSigns3_3,rateSigns3_4,rateSigns3_5,rateSigns4_0,rateSigns4_1,rateSigns4_3,rateSigns4_4,rateSigns4_5,rateSigns5_1,rateSigns5_3,rateSigns5_4,rateSigns5_5,rateSigns6_0,rateSigns6_3,rateSigns6_4,rateSigns6_5,rateSigns7_3,rateSigns7_4,rateSigns7_5,rateSigns8_0,rateSigns8_1,rateSigns8_2,rateSigns8_4,rateSigns8_5,rateSigns9_1,rateSigns9_2,rateSigns9_4,rateSigns9_5,rateSigns10_0,rateSigns10_2,rateSigns10_4,rateSigns10_5,rateSigns11_2,rateSigns11_4,rateSigns11_5,rateSigns12_0,rateSigns12_1,rateSigns12_4,rateSigns12_5,rateSigns13_1,rateSigns13_4,rateSigns13_5,rateSigns14_0,rateSigns14_4,rateSigns14_5,rateSigns15_4,rateSigns15_5,rateSigns16_0,rateSigns16_1,rateSigns16_2,rateSigns16_3,rateSigns16_5,rateSigns17_1,rateSigns17_2,rateSigns17_3,rateSigns17_5,rateSigns18_0,rateSigns18_2,rateSigns18_3,rateSigns18_5,rateSigns19_2,rateSigns19_3,rateSigns19_5,rateSigns20_0,rateSigns20_1,rateSigns20_3,rateSigns20_5,rateSigns21_1,rateSigns21_3,rateSigns21_5,rateSigns22_0,rateSigns22_3,rateSigns22_5,rateSigns23_3,rateSigns23_5,rateSigns24_0,rateSigns24_1,rateSigns24_2,rateSigns24_5,rateSigns25_1,rateSigns25_2,rateSigns25_5,rateSigns26_0,rateSigns26_2,rateSigns26_5,rateSigns27_2,rateSigns27_5,rateSigns28_0,rateSigns28_1,rateSigns28_5,rateSigns29_1,rateSigns29_5,rateSigns30_0,rateSigns30_5,rateSigns31_5,rateSigns32_0,rateSigns32_1,rateSigns32_2,rateSigns32_3,rateSigns32_4,rateSigns33_1,rateSigns33_2,rateSigns33_3,rateSigns33_4,rateSigns34_0,rateSigns34_2,rateSigns34_3,rateSigns34_4,rateSigns35_2,rateSigns35_3,rateSigns35_4,rateSigns36_0,rateSigns36_1,rateSigns36_3,rateSigns36_4,rateSigns37_1,rateSigns37_3,rateSigns37_4,rateSigns38_0,rateSigns38_3,rateSigns38_4,rateSigns39_3,rateSigns39_4,rateSigns40_0,rateSigns40_1,rateSigns40_2,rateSigns40_4,rateSigns41_1,rateSigns41_2,rateSigns41_4,rateSigns42_0,rateSigns42_2,rateSigns42_4,rateSigns43_2,rateSigns43_4,rateSigns44_0,rateSigns44_1,rateSigns44_4,rateSigns45_1,rateSigns45_4,rateSigns46_0,rateSigns46_4,rateSigns47_4,rateSigns48_0,rateSigns48_1,rateSigns48_2,rateSigns48_3,rateSigns49_1,rateSigns49_2,rateSigns49_3,rateSigns50_0,rateSigns50_2,rateSigns50_3,rateSigns51_2,rateSigns51_3,rateSigns52_0,rateSigns52_1,rateSigns52_3,rateSigns53_1,rateSigns53_3,rateSigns54_0,rateSigns54_3,rateSigns55_3,rateSigns56_0,rateSigns56_1,rateSigns56_2,rateSigns57_1,rateSigns57_2,rateSigns58_0,rateSigns58_2,rateSigns59_2,rateSigns60_0,rateSigns60_1,rateSigns61_1,rateSigns62_0]
def numeratorSigns : Fin 192 → Fin 6 → CoefficientSign := ![numeratorSigns0_0,numeratorSigns0_1,numeratorSigns0_2,numeratorSigns0_3,numeratorSigns0_4,numeratorSigns0_5,numeratorSigns1_1,numeratorSigns1_2,numeratorSigns1_3,numeratorSigns1_4,numeratorSigns1_5,numeratorSigns2_0,numeratorSigns2_2,numeratorSigns2_3,numeratorSigns2_4,numeratorSigns2_5,numeratorSigns3_2,numeratorSigns3_3,numeratorSigns3_4,numeratorSigns3_5,numeratorSigns4_0,numeratorSigns4_1,numeratorSigns4_3,numeratorSigns4_4,numeratorSigns4_5,numeratorSigns5_1,numeratorSigns5_3,numeratorSigns5_4,numeratorSigns5_5,numeratorSigns6_0,numeratorSigns6_3,numeratorSigns6_4,numeratorSigns6_5,numeratorSigns7_3,numeratorSigns7_4,numeratorSigns7_5,numeratorSigns8_0,numeratorSigns8_1,numeratorSigns8_2,numeratorSigns8_4,numeratorSigns8_5,numeratorSigns9_1,numeratorSigns9_2,numeratorSigns9_4,numeratorSigns9_5,numeratorSigns10_0,numeratorSigns10_2,numeratorSigns10_4,numeratorSigns10_5,numeratorSigns11_2,numeratorSigns11_4,numeratorSigns11_5,numeratorSigns12_0,numeratorSigns12_1,numeratorSigns12_4,numeratorSigns12_5,numeratorSigns13_1,numeratorSigns13_4,numeratorSigns13_5,numeratorSigns14_0,numeratorSigns14_4,numeratorSigns14_5,numeratorSigns15_4,numeratorSigns15_5,numeratorSigns16_0,numeratorSigns16_1,numeratorSigns16_2,numeratorSigns16_3,numeratorSigns16_5,numeratorSigns17_1,numeratorSigns17_2,numeratorSigns17_3,numeratorSigns17_5,numeratorSigns18_0,numeratorSigns18_2,numeratorSigns18_3,numeratorSigns18_5,numeratorSigns19_2,numeratorSigns19_3,numeratorSigns19_5,numeratorSigns20_0,numeratorSigns20_1,numeratorSigns20_3,numeratorSigns20_5,numeratorSigns21_1,numeratorSigns21_3,numeratorSigns21_5,numeratorSigns22_0,numeratorSigns22_3,numeratorSigns22_5,numeratorSigns23_3,numeratorSigns23_5,numeratorSigns24_0,numeratorSigns24_1,numeratorSigns24_2,numeratorSigns24_5,numeratorSigns25_1,numeratorSigns25_2,numeratorSigns25_5,numeratorSigns26_0,numeratorSigns26_2,numeratorSigns26_5,numeratorSigns27_2,numeratorSigns27_5,numeratorSigns28_0,numeratorSigns28_1,numeratorSigns28_5,numeratorSigns29_1,numeratorSigns29_5,numeratorSigns30_0,numeratorSigns30_5,numeratorSigns31_5,numeratorSigns32_0,numeratorSigns32_1,numeratorSigns32_2,numeratorSigns32_3,numeratorSigns32_4,numeratorSigns33_1,numeratorSigns33_2,numeratorSigns33_3,numeratorSigns33_4,numeratorSigns34_0,numeratorSigns34_2,numeratorSigns34_3,numeratorSigns34_4,numeratorSigns35_2,numeratorSigns35_3,numeratorSigns35_4,numeratorSigns36_0,numeratorSigns36_1,numeratorSigns36_3,numeratorSigns36_4,numeratorSigns37_1,numeratorSigns37_3,numeratorSigns37_4,numeratorSigns38_0,numeratorSigns38_3,numeratorSigns38_4,numeratorSigns39_3,numeratorSigns39_4,numeratorSigns40_0,numeratorSigns40_1,numeratorSigns40_2,numeratorSigns40_4,numeratorSigns41_1,numeratorSigns41_2,numeratorSigns41_4,numeratorSigns42_0,numeratorSigns42_2,numeratorSigns42_4,numeratorSigns43_2,numeratorSigns43_4,numeratorSigns44_0,numeratorSigns44_1,numeratorSigns44_4,numeratorSigns45_1,numeratorSigns45_4,numeratorSigns46_0,numeratorSigns46_4,numeratorSigns47_4,numeratorSigns48_0,numeratorSigns48_1,numeratorSigns48_2,numeratorSigns48_3,numeratorSigns49_1,numeratorSigns49_2,numeratorSigns49_3,numeratorSigns50_0,numeratorSigns50_2,numeratorSigns50_3,numeratorSigns51_2,numeratorSigns51_3,numeratorSigns52_0,numeratorSigns52_1,numeratorSigns52_3,numeratorSigns53_1,numeratorSigns53_3,numeratorSigns54_0,numeratorSigns54_3,numeratorSigns55_3,numeratorSigns56_0,numeratorSigns56_1,numeratorSigns56_2,numeratorSigns57_1,numeratorSigns57_2,numeratorSigns58_0,numeratorSigns58_2,numeratorSigns59_2,numeratorSigns60_0,numeratorSigns60_1,numeratorSigns61_1,numeratorSigns62_0]

theorem coefficient_signs (p : Parameters) (hp : Positive p) (row : Fin 192) :
    ∃ c : Certificate (literal p) (maskFace (rowMask row)) (rowSpecies row),
      (∀ j, HasSign (rateSigns row j) (c.rateCoefficient j)) ∧
      ∀ j, HasSign (numeratorSigns row j) (c.numerator j) := by
  fin_cases row
  · exact ⟨certificate0_0 p hp,rateCorrect0_0 p hp,numeratorCorrect0_0 p hp⟩
  · exact ⟨certificate0_1 p hp,rateCorrect0_1 p hp,numeratorCorrect0_1 p hp⟩
  · exact ⟨certificate0_2 p hp,rateCorrect0_2 p hp,numeratorCorrect0_2 p hp⟩
  · exact ⟨certificate0_3 p hp,rateCorrect0_3 p hp,numeratorCorrect0_3 p hp⟩
  · exact ⟨certificate0_4 p hp,rateCorrect0_4 p hp,numeratorCorrect0_4 p hp⟩
  · exact ⟨certificate0_5 p hp,rateCorrect0_5 p hp,numeratorCorrect0_5 p hp⟩
  · exact ⟨certificate1_1 p hp,rateCorrect1_1 p hp,numeratorCorrect1_1 p hp⟩
  · exact ⟨certificate1_2 p hp,rateCorrect1_2 p hp,numeratorCorrect1_2 p hp⟩
  · exact ⟨certificate1_3 p hp,rateCorrect1_3 p hp,numeratorCorrect1_3 p hp⟩
  · exact ⟨certificate1_4 p hp,rateCorrect1_4 p hp,numeratorCorrect1_4 p hp⟩
  · exact ⟨certificate1_5 p hp,rateCorrect1_5 p hp,numeratorCorrect1_5 p hp⟩
  · exact ⟨certificate2_0 p hp,rateCorrect2_0 p hp,numeratorCorrect2_0 p hp⟩
  · exact ⟨certificate2_2 p hp,rateCorrect2_2 p hp,numeratorCorrect2_2 p hp⟩
  · exact ⟨certificate2_3 p hp,rateCorrect2_3 p hp,numeratorCorrect2_3 p hp⟩
  · exact ⟨certificate2_4 p hp,rateCorrect2_4 p hp,numeratorCorrect2_4 p hp⟩
  · exact ⟨certificate2_5 p hp,rateCorrect2_5 p hp,numeratorCorrect2_5 p hp⟩
  · exact ⟨certificate3_2 p hp,rateCorrect3_2 p hp,numeratorCorrect3_2 p hp⟩
  · exact ⟨certificate3_3 p hp,rateCorrect3_3 p hp,numeratorCorrect3_3 p hp⟩
  · exact ⟨certificate3_4 p hp,rateCorrect3_4 p hp,numeratorCorrect3_4 p hp⟩
  · exact ⟨certificate3_5 p hp,rateCorrect3_5 p hp,numeratorCorrect3_5 p hp⟩
  · exact ⟨certificate4_0 p hp,rateCorrect4_0 p hp,numeratorCorrect4_0 p hp⟩
  · exact ⟨certificate4_1 p hp,rateCorrect4_1 p hp,numeratorCorrect4_1 p hp⟩
  · exact ⟨certificate4_3 p hp,rateCorrect4_3 p hp,numeratorCorrect4_3 p hp⟩
  · exact ⟨certificate4_4 p hp,rateCorrect4_4 p hp,numeratorCorrect4_4 p hp⟩
  · exact ⟨certificate4_5 p hp,rateCorrect4_5 p hp,numeratorCorrect4_5 p hp⟩
  · exact ⟨certificate5_1 p hp,rateCorrect5_1 p hp,numeratorCorrect5_1 p hp⟩
  · exact ⟨certificate5_3 p hp,rateCorrect5_3 p hp,numeratorCorrect5_3 p hp⟩
  · exact ⟨certificate5_4 p hp,rateCorrect5_4 p hp,numeratorCorrect5_4 p hp⟩
  · exact ⟨certificate5_5 p hp,rateCorrect5_5 p hp,numeratorCorrect5_5 p hp⟩
  · exact ⟨certificate6_0 p hp,rateCorrect6_0 p hp,numeratorCorrect6_0 p hp⟩
  · exact ⟨certificate6_3 p hp,rateCorrect6_3 p hp,numeratorCorrect6_3 p hp⟩
  · exact ⟨certificate6_4 p hp,rateCorrect6_4 p hp,numeratorCorrect6_4 p hp⟩
  · exact ⟨certificate6_5 p hp,rateCorrect6_5 p hp,numeratorCorrect6_5 p hp⟩
  · exact ⟨certificate7_3 p hp,rateCorrect7_3 p hp,numeratorCorrect7_3 p hp⟩
  · exact ⟨certificate7_4 p hp,rateCorrect7_4 p hp,numeratorCorrect7_4 p hp⟩
  · exact ⟨certificate7_5 p hp,rateCorrect7_5 p hp,numeratorCorrect7_5 p hp⟩
  · exact ⟨certificate8_0 p hp,rateCorrect8_0 p hp,numeratorCorrect8_0 p hp⟩
  · exact ⟨certificate8_1 p hp,rateCorrect8_1 p hp,numeratorCorrect8_1 p hp⟩
  · exact ⟨certificate8_2 p hp,rateCorrect8_2 p hp,numeratorCorrect8_2 p hp⟩
  · exact ⟨certificate8_4 p hp,rateCorrect8_4 p hp,numeratorCorrect8_4 p hp⟩
  · exact ⟨certificate8_5 p hp,rateCorrect8_5 p hp,numeratorCorrect8_5 p hp⟩
  · exact ⟨certificate9_1 p hp,rateCorrect9_1 p hp,numeratorCorrect9_1 p hp⟩
  · exact ⟨certificate9_2 p hp,rateCorrect9_2 p hp,numeratorCorrect9_2 p hp⟩
  · exact ⟨certificate9_4 p hp,rateCorrect9_4 p hp,numeratorCorrect9_4 p hp⟩
  · exact ⟨certificate9_5 p hp,rateCorrect9_5 p hp,numeratorCorrect9_5 p hp⟩
  · exact ⟨certificate10_0 p hp,rateCorrect10_0 p hp,numeratorCorrect10_0 p hp⟩
  · exact ⟨certificate10_2 p hp,rateCorrect10_2 p hp,numeratorCorrect10_2 p hp⟩
  · exact ⟨certificate10_4 p hp,rateCorrect10_4 p hp,numeratorCorrect10_4 p hp⟩
  · exact ⟨certificate10_5 p hp,rateCorrect10_5 p hp,numeratorCorrect10_5 p hp⟩
  · exact ⟨certificate11_2 p hp,rateCorrect11_2 p hp,numeratorCorrect11_2 p hp⟩
  · exact ⟨certificate11_4 p hp,rateCorrect11_4 p hp,numeratorCorrect11_4 p hp⟩
  · exact ⟨certificate11_5 p hp,rateCorrect11_5 p hp,numeratorCorrect11_5 p hp⟩
  · exact ⟨certificate12_0 p hp,rateCorrect12_0 p hp,numeratorCorrect12_0 p hp⟩
  · exact ⟨certificate12_1 p hp,rateCorrect12_1 p hp,numeratorCorrect12_1 p hp⟩
  · exact ⟨certificate12_4 p hp,rateCorrect12_4 p hp,numeratorCorrect12_4 p hp⟩
  · exact ⟨certificate12_5 p hp,rateCorrect12_5 p hp,numeratorCorrect12_5 p hp⟩
  · exact ⟨certificate13_1 p hp,rateCorrect13_1 p hp,numeratorCorrect13_1 p hp⟩
  · exact ⟨certificate13_4 p hp,rateCorrect13_4 p hp,numeratorCorrect13_4 p hp⟩
  · exact ⟨certificate13_5 p hp,rateCorrect13_5 p hp,numeratorCorrect13_5 p hp⟩
  · exact ⟨certificate14_0 p hp,rateCorrect14_0 p hp,numeratorCorrect14_0 p hp⟩
  · exact ⟨certificate14_4 p hp,rateCorrect14_4 p hp,numeratorCorrect14_4 p hp⟩
  · exact ⟨certificate14_5 p hp,rateCorrect14_5 p hp,numeratorCorrect14_5 p hp⟩
  · exact ⟨certificate15_4 p hp,rateCorrect15_4 p hp,numeratorCorrect15_4 p hp⟩
  · exact ⟨certificate15_5 p hp,rateCorrect15_5 p hp,numeratorCorrect15_5 p hp⟩
  · exact ⟨certificate16_0 p hp,rateCorrect16_0 p hp,numeratorCorrect16_0 p hp⟩
  · exact ⟨certificate16_1 p hp,rateCorrect16_1 p hp,numeratorCorrect16_1 p hp⟩
  · exact ⟨certificate16_2 p hp,rateCorrect16_2 p hp,numeratorCorrect16_2 p hp⟩
  · exact ⟨certificate16_3 p hp,rateCorrect16_3 p hp,numeratorCorrect16_3 p hp⟩
  · exact ⟨certificate16_5 p hp,rateCorrect16_5 p hp,numeratorCorrect16_5 p hp⟩
  · exact ⟨certificate17_1 p hp,rateCorrect17_1 p hp,numeratorCorrect17_1 p hp⟩
  · exact ⟨certificate17_2 p hp,rateCorrect17_2 p hp,numeratorCorrect17_2 p hp⟩
  · exact ⟨certificate17_3 p hp,rateCorrect17_3 p hp,numeratorCorrect17_3 p hp⟩
  · exact ⟨certificate17_5 p hp,rateCorrect17_5 p hp,numeratorCorrect17_5 p hp⟩
  · exact ⟨certificate18_0 p hp,rateCorrect18_0 p hp,numeratorCorrect18_0 p hp⟩
  · exact ⟨certificate18_2 p hp,rateCorrect18_2 p hp,numeratorCorrect18_2 p hp⟩
  · exact ⟨certificate18_3 p hp,rateCorrect18_3 p hp,numeratorCorrect18_3 p hp⟩
  · exact ⟨certificate18_5 p hp,rateCorrect18_5 p hp,numeratorCorrect18_5 p hp⟩
  · exact ⟨certificate19_2 p hp,rateCorrect19_2 p hp,numeratorCorrect19_2 p hp⟩
  · exact ⟨certificate19_3 p hp,rateCorrect19_3 p hp,numeratorCorrect19_3 p hp⟩
  · exact ⟨certificate19_5 p hp,rateCorrect19_5 p hp,numeratorCorrect19_5 p hp⟩
  · exact ⟨certificate20_0 p hp,rateCorrect20_0 p hp,numeratorCorrect20_0 p hp⟩
  · exact ⟨certificate20_1 p hp,rateCorrect20_1 p hp,numeratorCorrect20_1 p hp⟩
  · exact ⟨certificate20_3 p hp,rateCorrect20_3 p hp,numeratorCorrect20_3 p hp⟩
  · exact ⟨certificate20_5 p hp,rateCorrect20_5 p hp,numeratorCorrect20_5 p hp⟩
  · exact ⟨certificate21_1 p hp,rateCorrect21_1 p hp,numeratorCorrect21_1 p hp⟩
  · exact ⟨certificate21_3 p hp,rateCorrect21_3 p hp,numeratorCorrect21_3 p hp⟩
  · exact ⟨certificate21_5 p hp,rateCorrect21_5 p hp,numeratorCorrect21_5 p hp⟩
  · exact ⟨certificate22_0 p hp,rateCorrect22_0 p hp,numeratorCorrect22_0 p hp⟩
  · exact ⟨certificate22_3 p hp,rateCorrect22_3 p hp,numeratorCorrect22_3 p hp⟩
  · exact ⟨certificate22_5 p hp,rateCorrect22_5 p hp,numeratorCorrect22_5 p hp⟩
  · exact ⟨certificate23_3 p hp,rateCorrect23_3 p hp,numeratorCorrect23_3 p hp⟩
  · exact ⟨certificate23_5 p hp,rateCorrect23_5 p hp,numeratorCorrect23_5 p hp⟩
  · exact ⟨certificate24_0 p hp,rateCorrect24_0 p hp,numeratorCorrect24_0 p hp⟩
  · exact ⟨certificate24_1 p hp,rateCorrect24_1 p hp,numeratorCorrect24_1 p hp⟩
  · exact ⟨certificate24_2 p hp,rateCorrect24_2 p hp,numeratorCorrect24_2 p hp⟩
  · exact ⟨certificate24_5 p hp,rateCorrect24_5 p hp,numeratorCorrect24_5 p hp⟩
  · exact ⟨certificate25_1 p hp,rateCorrect25_1 p hp,numeratorCorrect25_1 p hp⟩
  · exact ⟨certificate25_2 p hp,rateCorrect25_2 p hp,numeratorCorrect25_2 p hp⟩
  · exact ⟨certificate25_5 p hp,rateCorrect25_5 p hp,numeratorCorrect25_5 p hp⟩
  · exact ⟨certificate26_0 p hp,rateCorrect26_0 p hp,numeratorCorrect26_0 p hp⟩
  · exact ⟨certificate26_2 p hp,rateCorrect26_2 p hp,numeratorCorrect26_2 p hp⟩
  · exact ⟨certificate26_5 p hp,rateCorrect26_5 p hp,numeratorCorrect26_5 p hp⟩
  · exact ⟨certificate27_2 p hp,rateCorrect27_2 p hp,numeratorCorrect27_2 p hp⟩
  · exact ⟨certificate27_5 p hp,rateCorrect27_5 p hp,numeratorCorrect27_5 p hp⟩
  · exact ⟨certificate28_0 p hp,rateCorrect28_0 p hp,numeratorCorrect28_0 p hp⟩
  · exact ⟨certificate28_1 p hp,rateCorrect28_1 p hp,numeratorCorrect28_1 p hp⟩
  · exact ⟨certificate28_5 p hp,rateCorrect28_5 p hp,numeratorCorrect28_5 p hp⟩
  · exact ⟨certificate29_1 p hp,rateCorrect29_1 p hp,numeratorCorrect29_1 p hp⟩
  · exact ⟨certificate29_5 p hp,rateCorrect29_5 p hp,numeratorCorrect29_5 p hp⟩
  · exact ⟨certificate30_0 p hp,rateCorrect30_0 p hp,numeratorCorrect30_0 p hp⟩
  · exact ⟨certificate30_5 p hp,rateCorrect30_5 p hp,numeratorCorrect30_5 p hp⟩
  · exact ⟨certificate31_5 p hp,rateCorrect31_5 p hp,numeratorCorrect31_5 p hp⟩
  · exact ⟨certificate32_0 p hp,rateCorrect32_0 p hp,numeratorCorrect32_0 p hp⟩
  · exact ⟨certificate32_1 p hp,rateCorrect32_1 p hp,numeratorCorrect32_1 p hp⟩
  · exact ⟨certificate32_2 p hp,rateCorrect32_2 p hp,numeratorCorrect32_2 p hp⟩
  · exact ⟨certificate32_3 p hp,rateCorrect32_3 p hp,numeratorCorrect32_3 p hp⟩
  · exact ⟨certificate32_4 p hp,rateCorrect32_4 p hp,numeratorCorrect32_4 p hp⟩
  · exact ⟨certificate33_1 p hp,rateCorrect33_1 p hp,numeratorCorrect33_1 p hp⟩
  · exact ⟨certificate33_2 p hp,rateCorrect33_2 p hp,numeratorCorrect33_2 p hp⟩
  · exact ⟨certificate33_3 p hp,rateCorrect33_3 p hp,numeratorCorrect33_3 p hp⟩
  · exact ⟨certificate33_4 p hp,rateCorrect33_4 p hp,numeratorCorrect33_4 p hp⟩
  · exact ⟨certificate34_0 p hp,rateCorrect34_0 p hp,numeratorCorrect34_0 p hp⟩
  · exact ⟨certificate34_2 p hp,rateCorrect34_2 p hp,numeratorCorrect34_2 p hp⟩
  · exact ⟨certificate34_3 p hp,rateCorrect34_3 p hp,numeratorCorrect34_3 p hp⟩
  · exact ⟨certificate34_4 p hp,rateCorrect34_4 p hp,numeratorCorrect34_4 p hp⟩
  · exact ⟨certificate35_2 p hp,rateCorrect35_2 p hp,numeratorCorrect35_2 p hp⟩
  · exact ⟨certificate35_3 p hp,rateCorrect35_3 p hp,numeratorCorrect35_3 p hp⟩
  · exact ⟨certificate35_4 p hp,rateCorrect35_4 p hp,numeratorCorrect35_4 p hp⟩
  · exact ⟨certificate36_0 p hp,rateCorrect36_0 p hp,numeratorCorrect36_0 p hp⟩
  · exact ⟨certificate36_1 p hp,rateCorrect36_1 p hp,numeratorCorrect36_1 p hp⟩
  · exact ⟨certificate36_3 p hp,rateCorrect36_3 p hp,numeratorCorrect36_3 p hp⟩
  · exact ⟨certificate36_4 p hp,rateCorrect36_4 p hp,numeratorCorrect36_4 p hp⟩
  · exact ⟨certificate37_1 p hp,rateCorrect37_1 p hp,numeratorCorrect37_1 p hp⟩
  · exact ⟨certificate37_3 p hp,rateCorrect37_3 p hp,numeratorCorrect37_3 p hp⟩
  · exact ⟨certificate37_4 p hp,rateCorrect37_4 p hp,numeratorCorrect37_4 p hp⟩
  · exact ⟨certificate38_0 p hp,rateCorrect38_0 p hp,numeratorCorrect38_0 p hp⟩
  · exact ⟨certificate38_3 p hp,rateCorrect38_3 p hp,numeratorCorrect38_3 p hp⟩
  · exact ⟨certificate38_4 p hp,rateCorrect38_4 p hp,numeratorCorrect38_4 p hp⟩
  · exact ⟨certificate39_3 p hp,rateCorrect39_3 p hp,numeratorCorrect39_3 p hp⟩
  · exact ⟨certificate39_4 p hp,rateCorrect39_4 p hp,numeratorCorrect39_4 p hp⟩
  · exact ⟨certificate40_0 p hp,rateCorrect40_0 p hp,numeratorCorrect40_0 p hp⟩
  · exact ⟨certificate40_1 p hp,rateCorrect40_1 p hp,numeratorCorrect40_1 p hp⟩
  · exact ⟨certificate40_2 p hp,rateCorrect40_2 p hp,numeratorCorrect40_2 p hp⟩
  · exact ⟨certificate40_4 p hp,rateCorrect40_4 p hp,numeratorCorrect40_4 p hp⟩
  · exact ⟨certificate41_1 p hp,rateCorrect41_1 p hp,numeratorCorrect41_1 p hp⟩
  · exact ⟨certificate41_2 p hp,rateCorrect41_2 p hp,numeratorCorrect41_2 p hp⟩
  · exact ⟨certificate41_4 p hp,rateCorrect41_4 p hp,numeratorCorrect41_4 p hp⟩
  · exact ⟨certificate42_0 p hp,rateCorrect42_0 p hp,numeratorCorrect42_0 p hp⟩
  · exact ⟨certificate42_2 p hp,rateCorrect42_2 p hp,numeratorCorrect42_2 p hp⟩
  · exact ⟨certificate42_4 p hp,rateCorrect42_4 p hp,numeratorCorrect42_4 p hp⟩
  · exact ⟨certificate43_2 p hp,rateCorrect43_2 p hp,numeratorCorrect43_2 p hp⟩
  · exact ⟨certificate43_4 p hp,rateCorrect43_4 p hp,numeratorCorrect43_4 p hp⟩
  · exact ⟨certificate44_0 p hp,rateCorrect44_0 p hp,numeratorCorrect44_0 p hp⟩
  · exact ⟨certificate44_1 p hp,rateCorrect44_1 p hp,numeratorCorrect44_1 p hp⟩
  · exact ⟨certificate44_4 p hp,rateCorrect44_4 p hp,numeratorCorrect44_4 p hp⟩
  · exact ⟨certificate45_1 p hp,rateCorrect45_1 p hp,numeratorCorrect45_1 p hp⟩
  · exact ⟨certificate45_4 p hp,rateCorrect45_4 p hp,numeratorCorrect45_4 p hp⟩
  · exact ⟨certificate46_0 p hp,rateCorrect46_0 p hp,numeratorCorrect46_0 p hp⟩
  · exact ⟨certificate46_4 p hp,rateCorrect46_4 p hp,numeratorCorrect46_4 p hp⟩
  · exact ⟨certificate47_4 p hp,rateCorrect47_4 p hp,numeratorCorrect47_4 p hp⟩
  · exact ⟨certificate48_0 p hp,rateCorrect48_0 p hp,numeratorCorrect48_0 p hp⟩
  · exact ⟨certificate48_1 p hp,rateCorrect48_1 p hp,numeratorCorrect48_1 p hp⟩
  · exact ⟨certificate48_2 p hp,rateCorrect48_2 p hp,numeratorCorrect48_2 p hp⟩
  · exact ⟨certificate48_3 p hp,rateCorrect48_3 p hp,numeratorCorrect48_3 p hp⟩
  · exact ⟨certificate49_1 p hp,rateCorrect49_1 p hp,numeratorCorrect49_1 p hp⟩
  · exact ⟨certificate49_2 p hp,rateCorrect49_2 p hp,numeratorCorrect49_2 p hp⟩
  · exact ⟨certificate49_3 p hp,rateCorrect49_3 p hp,numeratorCorrect49_3 p hp⟩
  · exact ⟨certificate50_0 p hp,rateCorrect50_0 p hp,numeratorCorrect50_0 p hp⟩
  · exact ⟨certificate50_2 p hp,rateCorrect50_2 p hp,numeratorCorrect50_2 p hp⟩
  · exact ⟨certificate50_3 p hp,rateCorrect50_3 p hp,numeratorCorrect50_3 p hp⟩
  · exact ⟨certificate51_2 p hp,rateCorrect51_2 p hp,numeratorCorrect51_2 p hp⟩
  · exact ⟨certificate51_3 p hp,rateCorrect51_3 p hp,numeratorCorrect51_3 p hp⟩
  · exact ⟨certificate52_0 p hp,rateCorrect52_0 p hp,numeratorCorrect52_0 p hp⟩
  · exact ⟨certificate52_1 p hp,rateCorrect52_1 p hp,numeratorCorrect52_1 p hp⟩
  · exact ⟨certificate52_3 p hp,rateCorrect52_3 p hp,numeratorCorrect52_3 p hp⟩
  · exact ⟨certificate53_1 p hp,rateCorrect53_1 p hp,numeratorCorrect53_1 p hp⟩
  · exact ⟨certificate53_3 p hp,rateCorrect53_3 p hp,numeratorCorrect53_3 p hp⟩
  · exact ⟨certificate54_0 p hp,rateCorrect54_0 p hp,numeratorCorrect54_0 p hp⟩
  · exact ⟨certificate54_3 p hp,rateCorrect54_3 p hp,numeratorCorrect54_3 p hp⟩
  · exact ⟨certificate55_3 p hp,rateCorrect55_3 p hp,numeratorCorrect55_3 p hp⟩
  · exact ⟨certificate56_0 p hp,rateCorrect56_0 p hp,numeratorCorrect56_0 p hp⟩
  · exact ⟨certificate56_1 p hp,rateCorrect56_1 p hp,numeratorCorrect56_1 p hp⟩
  · exact ⟨certificate56_2 p hp,rateCorrect56_2 p hp,numeratorCorrect56_2 p hp⟩
  · exact ⟨certificate57_1 p hp,rateCorrect57_1 p hp,numeratorCorrect57_1 p hp⟩
  · exact ⟨certificate57_2 p hp,rateCorrect57_2 p hp,numeratorCorrect57_2 p hp⟩
  · exact ⟨certificate58_0 p hp,rateCorrect58_0 p hp,numeratorCorrect58_0 p hp⟩
  · exact ⟨certificate58_2 p hp,rateCorrect58_2 p hp,numeratorCorrect58_2 p hp⟩
  · exact ⟨certificate59_2 p hp,rateCorrect59_2 p hp,numeratorCorrect59_2 p hp⟩
  · exact ⟨certificate60_0 p hp,rateCorrect60_0 p hp,numeratorCorrect60_0 p hp⟩
  · exact ⟨certificate60_1 p hp,rateCorrect60_1 p hp,numeratorCorrect60_1 p hp⟩
  · exact ⟨certificate61_1 p hp,rateCorrect61_1 p hp,numeratorCorrect61_1 p hp⟩
  · exact ⟨certificate62_0 p hp,rateCorrect62_0 p hp,numeratorCorrect62_0 p hp⟩

theorem row_absent : ∀ row : Fin 192, ¬ ProfileACanonical.present (rowMask row) (rowSpecies row) := by decide

theorem rows_complete : ∀ (mask : Fin 64) (i : Fin 6),
    ¬ ProfileACanonical.present mask.val i →
    ∃ row : Fin 192, rowMask row = mask.val ∧ rowSpecies row = i := by decide

/-- Every original coefficient realization has the same verified row signs.
The normalized positive speeds are retained in the certificate weights. -/
theorem original_certificates (B : Interaction) (hB : RealizesCanonical B)
    (row : Fin 192) :
    ∃ c : Certificate B (maskFace (rowMask row)) (rowSpecies row),
      (∀ j, HasSign (rateSigns row j) (c.rateCoefficient j)) ∧
      ∀ j, HasSign (numeratorSigns row j) (c.numerator j) := by
  let q : State := fun _ => 1
  have hq : ∀ j, 0 < q j := fun _ => zero_lt_one
  obtain ⟨hp,hrep⟩ := normalized_representation B q hB hq
  let p := normalizedParameters B q
  let d := PositiveEquilibriumNormalization.speed B q
  have hd : ∀ j, 0 < d j :=
    PositiveEquilibriumNormalization.speed_positive B q (diagonal_negative B hB) hq
  have he : (fun j k => d j * literal p j k) = B := by
    funext j k
    rw [literal_eq]
    change d j * ProfileACanonical.canonicalMatrix (normalizedParameters B q) j k = B j k
    rw [hrep]
    change d j * (B j k * 1 / d j) = B j k
    field_simp [(hd j).ne']
  obtain ⟨c,hr,hn⟩ := coefficient_signs p hp row
  rw [← he]
  exact ⟨c.rowScale d hd,c.rowScale_signs d hd (rateSigns row) (numeratorSigns row) hr hn⟩

end
end Maths.SixSpeciesClassification.ProfileARowCertificates
