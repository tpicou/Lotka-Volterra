import Maths.SixSpeciesClassification.Hybrid.Portfolio1201Zero
import Maths.SixSpeciesClassification.Hybrid.PortfolioSigned

/-! With a positive pivot, add a nonnegative multiple of row 5 to
row 0. Both rows vanish wherever row 0 must vanish on these eight faces.
Shift residual 2 by a multiple of residual 3. Its new absent value may have either sign. We use only
the algebraic contradiction for that system. No transformed flow is needed. -/
namespace Maths.SixSpeciesClassification.Hybrid.Portfolio1201Resident

open Maths.Counterexample
open PortfolioFourResident
open ProfileAFormalFaces (formalFace formalFace_absent formalRate_resident_of_principal)
open ProfileARowCertificates (maskFace)

noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

private def moved (t : Gains) (v b a : ℝ) : Gains :=
  {t with c := t.c + v*b, d := t.d + v*t.p, e := t.e + v, g := t.g + t.f*a, i := t.i + a}

private def adjust (a : ℝ) (x : State) (i : Species) : ℝ :=
  if i = 2 then x 2 - a*x 3 else x i

private def shift (v : ℝ) (z : State) (i : Species) : ℝ :=
  if i = 0 then z 0 + v*z 5 else z i

private theorem shift_rows {t : Gains} {u b v a : ℝ} {x z : State}
    (h : Rows t u b x z) (cancel : v*t.n = u) (ca : a*t.n = b) :
    Equations (moved t v b a) (adjust a x) (shift v z) := by
  have x0 : adjust a x 0 = x 0 := rfl
  have x1 : adjust a x 1 = x 1 := rfl
  have x2 : adjust a x 2 = x 2 - a*x 3 := rfl
  have x3 : adjust a x 3 = x 3 := rfl
  have x4 : adjust a x 4 = x 4 := rfl
  have x5 : adjust a x 5 = x 5 := rfl
  have y0 : shift v z 0 = z 0 + v*z 5 := rfl
  have y1 : shift v z 1 = z 1 := rfl
  have y2 : shift v z 2 = z 2 := rfl
  have y5 : shift v z 5 = z 5 := rfl
  refine ⟨?_, ?_, ?_, h.r3, h.r4, ?_⟩
  · rw [y0,h.r0,h.r5,x0,x3,x4,x5,← cancel]
    dsimp only [moved]
    ring
  · rw [y1,h.r1,x1,x2,x3,x5]
    dsimp only [moved]
    ring
  · rw [y2,h.r2,x0,x1,x2,x3,x4,x5]
    dsimp only [moved]
    ring
  · rw [y5,h.r5,x2,x4,x5,← ca]
    dsimp only [moved]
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
      w (maskFace 10)*f (maskFace 10) + w (maskFace 14)*f (maskFace 14) +
      w (maskFace 42)*f (maskFace 42) + w (maskFace 41)*f (maskFace 41) +
      w (maskFace 56)*f (maskFace 56) + w (maskFace 36)*f (maskFace 36) +
      w (maskFace 37)*f (maskFace 37) + w (maskFace 44)*f (maskFace 44) := by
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
theorem Law.positive {t : Gains} {u b : ℝ} {q : State} {w : Face → ℝ} {x z : Face → State}
    (d : Law t u b q w x z) (hn : 0 < t.n) : False := by
  let v := u / t.n
  have hv : 0 ≤ v := div_nonneg d.extra hn.le
  have cancel : v*t.n = u := div_mul_cancel₀ _ hn.ne'
  let a := b / t.n
  have ha : 0 ≤ a := div_nonneg d.cross hn.le
  have ca : a*t.n = b := div_mul_cancel₀ _ hn.ne'
  have h := d.gains
  have good : Nonneg (moved t v b a) :=
    ⟨h.a,h.b,add_nonneg h.c (mul_nonneg hv d.cross),add_nonneg h.d (mul_nonneg hv h.p),add_nonneg h.e hv,
      h.f,add_nonneg h.g (mul_nonneg h.f ha),h.h,add_nonneg h.i ha,h.j,h.k,h.l,h.m,h.n,h.p⟩
  let piece (S : Face) : PortfolioFirst.Piece (moved t v b a) :=
    { w := w S
      x := fun i => w S * adjust a (x S) i
      z := fun i => w S * shift v (z S) i
      nn := d.nn S
      zero := by
        intro he i
        rw [he, zero_mul]
      eq := scale_rows (shift_rows (d.rows S) cancel ca) (w S) }
  have absent (S : Face) (i : Species) (hi : label i ∉ S ∧ (i = 2 → label 3 ∉ S)) :
      (piece S).x i = (piece S).w * adjust a q i := by
    change w S * adjust a (x S) i = w S * adjust a q i
    by_cases h2 : i = 2
    · subst i
      simp only [adjust,ite_true,d.absent S 2 hi.1,d.absent S 3 (hi.2 rfl)]
    · simp only [adjust,ite_eq_right h2,d.absent S i hi.1]
  have resident (S : Face) (i : Species) (hi : label i ∈ S ∧ (i = 0 → label 5 ∈ S)) :
      (piece S).z i = 0 := by
    change w S * shift v (z S) i = 0
    by_cases hi0 : i = 0
    · subst i
      simp only [shift,ite_true,d.resident S 0 hi.1,d.resident S 5 (hi.2 rfl),
        mul_zero,add_zero]
    · rw [shift, ite_eq_right hi0, d.resident S i hi.1, mul_zero]
  have positive (i : Species) (hi : i ≠ 2) : 0 < adjust a q i := by
    simpa only [adjust,ite_eq_right hi] using d.pos i
  refine PortfolioSigned.excludes ?_ good positive
  refine ⟨piece (maskFace 10), piece (maskFace 14), piece (maskFace 42),
    piece (maskFace 41), piece (maskFace 56), piece (maskFace 36), piece (maskFace 37),
    piece (maskFace 44), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨absent (maskFace 10) 0 (by decide +kernel), resident (maskFace 10) 1 (by decide +kernel),
      resident (maskFace 10) 2 (by decide +kernel), absent (maskFace 10) 3 (by decide +kernel),
      absent (maskFace 10) 4 (by decide +kernel), absent (maskFace 10) 5 (by decide +kernel)⟩
  · exact ⟨absent (maskFace 14) 0 (by decide +kernel), resident (maskFace 14) 1 (by decide +kernel),
      resident (maskFace 14) 2 (by decide +kernel), absent (maskFace 14) 3 (by decide +kernel),
      resident (maskFace 14) 4 (by decide +kernel), absent (maskFace 14) 5 (by decide +kernel)⟩
  · exact ⟨absent (maskFace 42) 0 (by decide +kernel), resident (maskFace 42) 1 (by decide +kernel),
      resident (maskFace 42) 2 (by decide +kernel), absent (maskFace 42) 3 (by decide +kernel),
      absent (maskFace 42) 4 (by decide +kernel), resident (maskFace 42) 5 (by decide +kernel)⟩
  · exact ⟨resident (maskFace 41) 0 (by decide +kernel), absent (maskFace 41) 1 (by decide +kernel),
      resident (maskFace 41) 2 (by decide +kernel), absent (maskFace 41) 3 (by decide +kernel),
      absent (maskFace 41) 4 (by decide +kernel), resident (maskFace 41) 5 (by decide +kernel)⟩
  · exact ⟨absent (maskFace 56) 0 (by decide +kernel), absent (maskFace 56) 1 (by decide +kernel),
      resident (maskFace 56) 2 (by decide +kernel), resident (maskFace 56) 3 (by decide +kernel),
      absent (maskFace 56) 4 (by decide +kernel), resident (maskFace 56) 5 (by decide +kernel)⟩
  · exact ⟨absent (maskFace 36) 0 (by decide +kernel), absent (maskFace 36) 1 (by decide +kernel),
      absent (maskFace 36) 2 (by decide +kernel), absent (maskFace 36) 3 (by decide +kernel),
      resident (maskFace 36) 4 (by decide +kernel), resident (maskFace 36) 5 (by decide +kernel)⟩
  · exact ⟨resident (maskFace 37) 0 (by decide +kernel), absent (maskFace 37) 1 (by decide +kernel),
      absent (maskFace 37) 2 (by decide +kernel), absent (maskFace 37) 3 (by decide +kernel),
      resident (maskFace 37) 4 (by decide +kernel), resident (maskFace 37) 5 (by decide +kernel)⟩
  · exact ⟨absent (maskFace 44) 0 (by decide +kernel), absent (maskFace 44) 1 (by decide +kernel),
      resident (maskFace 44) 2 (by decide +kernel), absent (maskFace 44) 3 (by decide +kernel),
      resident (maskFace 44) 4 (by decide +kernel), resident (maskFace 44) 5 (by decide +kernel)⟩
  · have h := list_sum w d.nn d.support (fun _ => 1)
    simp only [mul_one, d.total] at h
    exact h.symm
  · intro i
    have he := shift_mean d.mean hv i
    rw [list_sum w d.nn d.support (fun S => shift v (z S) i)] at he
    exact he

/-- No saturated mixture is supported by the eight-face group of point
1201, including all optional deletions and all zero-weight subfamilies. -/
theorem not_saturated {B : Interaction} {r : State}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits (0x76b8a8208,0x369000200) B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (equilibrium : ∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0)
    (w : Face → ℝ) (nn : ∀ S, 0 ≤ w S) (total : ∑ S, w S = 1)
    (support : ∀ S, 0 < w S → S ∈ group) :
    ¬ ∀ i, (∑ S, w S * rate B r S i) ≤ 0 := by
  intro mean
  obtain ⟨q,hq,eq⟩ := equilibrium
  obtain ⟨t,u,b,ht,hu,hb,rows⟩ := normalized diag fit eq
  have d : Law t u b (fun i => q (label i)) w
      (fun S i => (q - formalFace B r S) (label i))
      (fun S i => rho B r S (label i)) := by
    refine ⟨ht,hu,hb,fun i => hq (label i),nn,total,support,rows,?_,?_,?_⟩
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
end Maths.SixSpeciesClassification.Hybrid.Portfolio1201Resident
