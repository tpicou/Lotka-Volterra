import Maths.SixSpeciesClassification.Hybrid.Portfolio1201Rows

/-! The row operation for point 1201 uses n as a pivot. This argument
covers every deletion for which that pivot vanishes. -/
namespace Maths.SixSpeciesClassification.Hybrid.Portfolio1201Resident

open Maths.Counterexample
open PortfolioFourResident
open ProfileAFormalFaces (formalFace formalFace_absent formalRate_resident_of_principal)
open ProfileARowCertificates (maskFace)

noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

/-- q, x and z have the new coordinates. S and the law w retain the
original mask labels. The residuals x need no coordinatewise sign bounds. -/
structure Law (t : Gains) (u b : ℝ) (q : State) (w : Face → ℝ) (x z : Face → State) : Prop where
  gains : Nonneg t
  extra : 0 ≤ u
  cross : 0 ≤ b
  pos : ∀ i, 0 < q i
  nn : ∀ S, 0 ≤ w S
  total : ∑ S, w S = 1
  support : ∀ S, 0 < w S → S ∈ group
  rows : ∀ S, Rows t u b (x S) (z S)
  absent : ∀ S i, label i ∉ S → x S i = q i
  resident : ∀ S i, label i ∈ S → z S i = 0
  mean : ∀ i, (∑ S, w S * z S i) ≤ 0

/-- Rows 4 and 5 force the mean of x₅ to be nonpositive, hence so is
the mean of x₃. Only mask 56 can have x₃ ≤ 0, but its z₄ is positive. -/
theorem Law.zero {t : Gains} {u b : ℝ} {q : State} {w : Face → ℝ} {x z : Face → State}
    (d : Law t u b q w x z) (hn : t.n = 0) : False := by
  let T := ∑ S, w S*x S 3
  let V := ∑ S, w S*x S 4
  let U := ∑ S, w S*x S 5
  have other : ∀ S ∈ group, S ≠ maskFace 56 → label 3 ∉ S := by decide +kernel
  have h4 := d.absent (maskFace 56) 4 (by decide +kernel)
  have h5 := (d.rows (maskFace 56)).r5
  rw [d.resident (maskFace 56) 5 (by decide +kernel),hn,h4,zero_mul,sub_zero] at h5
  have p5 : 0 ≤ x (maskFace 56) 5 := by
    by_contra! bad
    have h3 := (d.rows (maskFace 56)).r3
    rw [d.resident (maskFace 56) 3 (by decide +kernel)] at h3
    have le3 : x (maskFace 56) 3 ≤ 0 := by
      linarith only [h3,mul_nonpos_of_nonneg_of_nonpos d.gains.l bad.le]
    linarith only [h5,bad,mul_nonpos_of_nonneg_of_nonpos d.cross le3,
      mul_nonneg d.gains.p (d.pos 4).le]
  have p3 : 0 ≤ x (maskFace 56) 3 := by
    have h3 := (d.rows (maskFace 56)).r3
    rw [d.resident (maskFace 56) 3 (by decide +kernel)] at h3
    linarith only [h3, mul_nonneg d.gains.l p5]
  have p4 : 0 < z (maskFace 56) 4 := by
    rw [(d.rows (maskFace 56)).r4,h4]
    exact add_pos_of_pos_of_nonneg (d.pos 4) (mul_nonneg d.gains.m p5)
  have off (S : Face) (hp : 0 < w S) (h : S ≠ maskFace 56) : 0 < w S * x S 3 := by
    rw [d.absent S 3 (other S (d.support S hp) h)]
    exact mul_pos hp (d.pos 3)
  have n3 (S : Face) (_ : S ∈ (Finset.univ : Finset Face)) : 0 ≤ w S*x S 3 := by
    rcases (d.nn S).eq_or_lt with e|hp
    · rw [← e,zero_mul]
    by_cases h : S = maskFace 56
    · rw [h]
      exact mul_nonneg (d.nn _) p3
    exact (off S hp h).le
  have t0 : 0 ≤ T := Finset.sum_nonneg n3
  have hu : U ≤ t.p * V := by
    have e : U + b*T - t.p * V ≤ 0 := by
      refine le_of_eq_of_le ?_ (d.mean 5)
      dsimp only [U,T,V]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro S _
      rw [(d.rows S).r5,hn]
      ring
    linarith only [e,mul_nonneg d.cross t0]
  have hv : V + t.m * U ≤ 0 := by
    refine le_of_eq_of_le ?_ (d.mean 4)
    dsimp only [V,U]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _
    rw [(d.rows S).r4]
    ring
  have hu0 : U ≤ 0 := by
    by_contra! hp
    have v0 : V ≤ 0 := by linarith only [hv, mul_nonneg d.gains.m hp.le]
    exact hp.not_ge (hu.trans (mul_nonpos_of_nonneg_of_nonpos d.gains.p v0))
  have ht : T ≤ 0 := by
    refine le_trans ?_ (mul_nonpos_of_nonneg_of_nonpos d.gains.l hu0)
    apply sub_nonpos.mp
    refine le_of_eq_of_le ?_ (d.mean 3)
    dsimp only [T,U]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro S _
    rw [(d.rows S).r3]
    ring
  have single (f : Face → ℝ) : ∑ S, w S*f S = w (maskFace 56)*f (maskFace 56) := by
    apply Finset.sum_eq_single
    · intro S _ hs
      have nonpos : w S ≤ 0 := by
        apply not_lt.mp
        intro hp
        exact (off S hp hs).not_ge ((Finset.single_le_sum n3 (Finset.mem_univ S)).trans ht)
      rw [le_antisymm nonpos (d.nn S),zero_mul]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have mass := single (fun _ => 1)
  simp only [mul_one,d.total] at mass
  have le := d.mean 4
  rw [single (fun S => z S 4), ← mass, one_mul] at le
  exact p4.not_ge le

open Lean Elab Command in
run_cmd do
  for decl in #[``Law.zero] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Portfolio1201Resident
