import Maths.SixSpeciesClassification.Hybrid.Portfolio1435Zero
import Maths.SixSpeciesClassification.Hybrid.PortfolioFirst

/-! With a positive pivot, add a nonnegative multiple of row 5 to
row 0. Both rows vanish wherever row 0 must vanish on these eight faces.
The transformed residuals satisfy the system of point 2028. We use only
the algebraic contradiction for that system. No transformed flow is needed. -/
namespace Maths.SixSpeciesClassification.Hybrid.Portfolio1435Resident

open Maths.Counterexample
open PortfolioFourResident
open ProfileAFormalFaces (formalFace formalFace_absent formalRate_resident_of_principal)
open ProfileARowCertificates (maskFace)

noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

private def moved (t : Gains) (v : ℝ) : Gains :=
  {t with d := t.d + v*t.p, e := t.e + v}

private def shift (v : ℝ) (z : State) (i : Species) : ℝ :=
  if i = 0 then z 0 + v*z 5 else z i

private theorem shift_rows {t : Gains} {u v : ℝ} {x z : State}
    (h : Rows t u x z) (cancel : v*t.n = u) : Equations (moved t v) x (shift v z) := by
  refine ⟨?_, h.r1, h.r2, h.r3, h.r4, h.r5⟩
  simp only [shift, ite_true, moved, h.r0, h.r5, ← cancel]
  ring

private theorem shift_mean {w : Face → ℝ} {z : Face → State} {v : ℝ}
    (mean : ∀ i, (∑ S, w S*z S i) ≤ 0) (hv : 0 ≤ v) (i : Species) :
    (∑ S, w S*shift v (z S) i) ≤ 0 := by
  by_cases hi : i = 0
  · subst i
    refine le_of_eq_of_le ?_ (add_nonpos (mean 0) (mul_nonpos_of_nonneg_of_nonpos hv (mean 5)))
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _
    simp only [shift, ite_true]
    ring
  · simpa only [shift,ite_eq_right hi] using mean i

private theorem scale_rows {t : Gains} {x z : State} (h : Equations t x z) (u : ℝ) :
    Equations t (fun i => u*x i) (fun i => u*z i) := by
  constructor
  · rw [h.r0]
    ring
  · rw [h.r1]
    ring
  · rw [h.r2]
    ring
  · rw [h.r3]
    ring
  · rw [h.r4]
    ring
  · rw [h.r5]
    ring

private theorem list_sum (w : Face → ℝ) (nn : ∀ S, 0 ≤ w S)
    (support : ∀ S, 0 < w S → S ∈ group) (f : Face → ℝ) :
    ∑ S, w S*f S =
      w (maskFace 17)*f (maskFace 17) + w (maskFace 25)*f (maskFace 25) +
      w (maskFace 49)*f (maskFace 49) + w (maskFace 50)*f (maskFace 50) +
      w (maskFace 52)*f (maskFace 52) + w (maskFace 40)*f (maskFace 40) +
      w (maskFace 42)*f (maskFace 42) + w (maskFace 56)*f (maskFace 56) := by
  have h : ∑ S ∈ group, w S*f S = ∑ S, w S*f S := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro S _ hS
    rw [le_antisymm (not_lt.mp fun hp => hS (support S hp)) (nn S), zero_mul]
  rw [← h, group, Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  ac_rfl

/-- The same original support weights produce the eight pieces.
Only two masks require the changed row to vanish. For both masks,
the other resident row vanishes too. -/
theorem Law.positive {t : Gains} {u : ℝ} {q : State} {w : Face → ℝ} {x z : Face → State}
    (d : Law t u q w x z) (hn : 0 < t.n) : False := by
  let v := u / t.n
  have hv : 0 ≤ v := div_nonneg d.extra hn.le
  have cancel : v*t.n = u := div_mul_cancel₀ _ hn.ne'
  have h := d.gains
  have good : Nonneg (moved t v) :=
    ⟨h.a,h.b,h.c,add_nonneg h.d (mul_nonneg hv h.p),add_nonneg h.e hv,
      h.f,h.g,h.h,h.i,h.j,h.k,h.l,h.m,h.n,h.p⟩
  let piece (S : Face) : PortfolioFirst.Piece (moved t v) :=
    { w := w S
      x := fun i => w S * x S i
      z := fun i => w S * shift v (z S) i
      nn := d.nn S
      zero := by
        intro he i
        rw [he, zero_mul]
      eq := scale_rows (shift_rows (d.rows S) cancel) (w S) }
  have absent (S : Face) (i : Species) (hi : label i ∉ S) :
      (piece S).x i = (piece S).w * q i := by
    change w S * x S i = w S * q i
    rw [d.absent S i hi]
  have resident (S : Face) (i : Species) (hi : label i ∈ S ∧ (i = 0 → label 5 ∈ S)) :
      (piece S).z i = 0 := by
    change w S * shift v (z S) i = 0
    by_cases hi0 : i = 0
    · subst i
      simp only [shift,ite_true,d.resident S 0 hi.1,d.resident S 5 (hi.2 rfl),
        mul_zero,add_zero]
    · rw [shift, ite_eq_right hi0, d.resident S i hi.1, mul_zero]
  refine PortfolioFirst.excludes ?_ good d.pos
  refine ⟨piece (maskFace 17), piece (maskFace 25), piece (maskFace 49),
    piece (maskFace 50), piece (maskFace 52), piece (maskFace 40), piece (maskFace 42),
    piece (maskFace 56), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨absent (maskFace 17) 0 (by decide +kernel), resident (maskFace 17) 1 (by decide +kernel),
      resident (maskFace 17) 2 (by decide +kernel), absent (maskFace 17) 3 (by decide +kernel),
      absent (maskFace 17) 4 (by decide +kernel), absent (maskFace 17) 5 (by decide +kernel)⟩
  · exact ⟨absent (maskFace 25) 0 (by decide +kernel), resident (maskFace 25) 1 (by decide +kernel),
      resident (maskFace 25) 2 (by decide +kernel), absent (maskFace 25) 3 (by decide +kernel),
      resident (maskFace 25) 4 (by decide +kernel), absent (maskFace 25) 5 (by decide +kernel)⟩
  · exact ⟨absent (maskFace 49) 0 (by decide +kernel), resident (maskFace 49) 1 (by decide +kernel),
      resident (maskFace 49) 2 (by decide +kernel), absent (maskFace 49) 3 (by decide +kernel),
      absent (maskFace 49) 4 (by decide +kernel), resident (maskFace 49) 5 (by decide +kernel)⟩
  · exact ⟨resident (maskFace 50) 0 (by decide +kernel), absent (maskFace 50) 1 (by decide +kernel),
      resident (maskFace 50) 2 (by decide +kernel), absent (maskFace 50) 3 (by decide +kernel),
      absent (maskFace 50) 4 (by decide +kernel), resident (maskFace 50) 5 (by decide +kernel)⟩
  · exact ⟨absent (maskFace 52) 0 (by decide +kernel), absent (maskFace 52) 1 (by decide +kernel),
      resident (maskFace 52) 2 (by decide +kernel), resident (maskFace 52) 3 (by decide +kernel),
      absent (maskFace 52) 4 (by decide +kernel), resident (maskFace 52) 5 (by decide +kernel)⟩
  · exact ⟨absent (maskFace 40) 0 (by decide +kernel), absent (maskFace 40) 1 (by decide +kernel),
      absent (maskFace 40) 2 (by decide +kernel), absent (maskFace 40) 3 (by decide +kernel),
      resident (maskFace 40) 4 (by decide +kernel), resident (maskFace 40) 5 (by decide +kernel)⟩
  · exact ⟨resident (maskFace 42) 0 (by decide +kernel), absent (maskFace 42) 1 (by decide +kernel),
      absent (maskFace 42) 2 (by decide +kernel), absent (maskFace 42) 3 (by decide +kernel),
      resident (maskFace 42) 4 (by decide +kernel), resident (maskFace 42) 5 (by decide +kernel)⟩
  · exact ⟨absent (maskFace 56) 0 (by decide +kernel), absent (maskFace 56) 1 (by decide +kernel),
      resident (maskFace 56) 2 (by decide +kernel), absent (maskFace 56) 3 (by decide +kernel),
      resident (maskFace 56) 4 (by decide +kernel), resident (maskFace 56) 5 (by decide +kernel)⟩
  · have h := list_sum w d.nn d.support (fun _ => 1)
    simp only [mul_one, d.total] at h
    exact h.symm
  · intro i
    have he := shift_mean d.mean hv i
    rw [list_sum w d.nn d.support (fun S => shift v (z S) i)] at he
    exact he

/-- No saturated mixture is supported by the eight-face group of point
1435, including all optional deletions and all zero-weight subfamilies. -/
theorem not_saturated {B : Interaction} {r : State}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits (0x7e3892410,0x682012010) B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (equilibrium : ∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0)
    (w : Face → ℝ) (nn : ∀ S, 0 ≤ w S) (total : ∑ S, w S = 1)
    (support : ∀ S, 0 < w S → S ∈ group) :
    ¬ ∀ i, (∑ S, w S * rate B r S i) ≤ 0 := by
  intro mean
  obtain ⟨q,hq,eq⟩ := equilibrium
  obtain ⟨t,u,ht,hu,rows⟩ := normalized diag fit eq
  have d : Law t u (fun i => q (label i)) w
      (fun S i => (q - formalFace B r S) (label i))
      (fun S i => rho B r S (label i)) := by
    refine ⟨ht,hu,fun i => hq (label i),nn,total,support,rows,?_,?_,?_⟩
    · intro S i hi
      rw [Pi.sub_apply,formalFace_absent B r S (label i) hi,sub_zero]
    · intro S i hi
      have h : rate B r S (label i) = 0 :=
        formalRate_resident_of_principal B r principal S (label i) hi
      rw [rho,h,zero_div]
    · intro i
      simp only [rho, ← mul_div_assoc, ← Finset.sum_div]
      exact div_nonpos_of_nonpos_of_nonneg (mean (label i)) (neg_pos.mpr (diag (label i))).le
  rcases ht.n.eq_or_lt with hn|hn
  · exact d.zero hn.symm
  · exact d.positive hn

open Lean Elab Command in
run_cmd do
  for decl in #[``Law.positive, ``not_saturated] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Portfolio1435Resident
