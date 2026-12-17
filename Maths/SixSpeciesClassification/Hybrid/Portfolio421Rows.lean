import Maths.SixSpeciesClassification.Hybrid.PortfolioFirstData

/-! The point 421 growth equations in the coordinates used for the
eight-face argument at 2028. Face masks always use the original labels.
The optional terms u and b enter rows zero and five. -/
namespace Maths.SixSpeciesClassification.Hybrid.Portfolio421Resident

open Maths.Counterexample
open PortfolioFourResident
open ProfileAFormalFaces (formalFace formalFace_absent formalRate_resident_of_principal)
open ProfileARowCertificates (maskFace)

noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def group : Finset Face :=
  {maskFace 18, maskFace 19, maskFace 33, maskFace 37,
   maskFace 50, maskFace 52, maskFace 56, maskFace 49}

/-- Original 421 label corresponding to a 2028 coordinate. -/
def label : Species → Species := ![2,1,4,3,0,5]

private def plain (B : Interaction) (i j : Species) : ℝ := -B i j / -B i i

private def M (B : Interaction) (i j : Species) : ℝ := plain B (label i) (label j)

private def gains (C : Interaction) : Gains :=
  ⟨-C 2 0,C 2 1,C 0 3,-C 0 4,C 0 5,-C 1 2,-C 1 3,-C 1 5,
    C 2 3,-C 2 4,C 2 5,-C 3 5,C 4 5,-C 5 2,-C 5 4⟩

private structure Sparse (C : Interaction) : Prop where
  diag : ∀ i, C i i = 1
  z01 : C 0 1 = 0
  z10 : C 1 0 = 0
  z14 : C 1 4 = 0
  z30 : C 3 0 = 0
  z31 : C 3 1 = 0
  z32 : C 3 2 = 0
  z34 : C 3 4 = 0
  z40 : C 4 0 = 0
  z41 : C 4 1 = 0
  z42 : C 4 2 = 0
  z43 : C 4 3 = 0
  z50 : C 5 0 = 0
  z51 : C 5 1 = 0

private theorem extract {B : Interaction} (diag : ∀ i, B i i < 0)
    (fit : WallOptional.Fits (0x766d10420,0x544d00400) B) :
    Sparse (M B) ∧ Nonneg (gains (M B)) ∧ 0 ≤ M B 0 2 ∧ 0 ≤ M B 5 3 := by
  have zero (i j : Species)
      (h : CondensedFacetRules.pattern 0x766d10420 0x544d00400 (label i) (label j) = 0) :
      M B i j = 0 := by
    have z : B (label i) (label j) = 0 := (fit (label i) (label j)).elim id (fun g => g.1 h)
    rw [M,plain,z,neg_zero,zero_div]
  have pos (i j : Species)
      (h : CondensedFacetRules.pattern 0x766d10420 0x544d00400 (label i) (label j) = 1) :
      0 ≤ -M B i j := by
    have p : 0 ≤ B (label i) (label j) := (fit (label i) (label j)).elim (fun z => z.ge) (fun g => (g.2.1 h).le)
    exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr p) (neg_pos.mpr (diag (label i))).le)
  have neg (i j : Species)
      (h : CondensedFacetRules.pattern 0x766d10420 0x544d00400 (label i) (label j) = 2) :
      0 ≤ M B i j := by
    have p : B (label i) (label j) ≤ 0 := (fit (label i) (label j)).elim (fun z => z.le) (fun g => (g.2.2 h).le)
    exact div_nonneg (neg_nonneg.mpr p) (neg_pos.mpr (diag (label i))).le
  constructor
  · exact ⟨fun i => div_self (neg_pos.mpr (diag (label i))).ne',
      zero 0 1 (by decide +kernel),zero 1 0 (by decide +kernel),
      zero 1 4 (by decide +kernel),
      zero 3 0 (by decide +kernel),zero 3 1 (by decide +kernel),
      zero 3 2 (by decide +kernel),zero 3 4 (by decide +kernel),
      zero 4 0 (by decide +kernel),zero 4 1 (by decide +kernel),
      zero 4 2 (by decide +kernel),zero 4 3 (by decide +kernel),
      zero 5 0 (by decide +kernel),zero 5 1 (by decide +kernel)⟩
  · exact ⟨⟨pos 2 0 (by decide +kernel),neg 2 1 (by decide +kernel),
      neg 0 3 (by decide +kernel),(neg_nonneg.mpr (zero 0 4 (by decide +kernel)).le),
      neg 0 5 (by decide +kernel),pos 1 2 (by decide +kernel),
      (neg_nonneg.mpr (zero 1 3 (by decide +kernel)).le),(neg_nonneg.mpr (zero 1 5 (by decide +kernel)).le),
      neg 2 3 (by decide +kernel),(neg_nonneg.mpr (zero 2 4 (by decide +kernel)).le),
      neg 2 5 (by decide +kernel),pos 3 5 (by decide +kernel),
      neg 4 5 (by decide +kernel),pos 5 2 (by decide +kernel),
      pos 5 4 (by decide +kernel)⟩,neg 0 2 (by decide +kernel),neg 5 3 (by decide +kernel)⟩

private def row (C : Interaction) (x : State) (i : Species) : ℝ :=
  C i 4 * x 4 + (C i 1 * x 1 + (C i 0 * x 0 + (C i 3 * x 3 + (C i 2 * x 2 + (C i 5 * x 5)))))

private theorem expanded {B : Interaction} {q r : State}
    (eq : ∀ i, perCapita B r q i = 0) (S : Face) (i : Species) :
    rho B r S (label i) = row (M B) (fun j => (q - formalFace B r S) (label j)) i := by
  have full (i : Species) : rate B r S i =
      ∑ j, -B i j * (q - formalFace B r S) j := by
    change r i + ∑ j, B i j * formalFace B r S j = _
    have h : r i + ∑ j, B i j * q j = 0 := eq i
    simp only [Pi.sub_apply,mul_sub,neg_mul,Finset.sum_sub_distrib,Finset.sum_neg_distrib]
    linarith only [h]
  have same (i : Species) : rho B r S i = ∑ j, plain B i j * (q - formalFace B r S) j := by
    rw [rho,full,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [plain,div_mul_eq_mul_div]
  rw [same]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl

structure Rows (t : Gains) (u b : ℝ) (x y : State) : Prop where
  r0 : y 0 = x 0 + u*x 2 + t.c*x 3 - t.d*x 4 + t.e*x 5
  r1 : y 1 = x 1 - t.f*x 2 - t.g*x 3 - t.h*x 5
  r2 : y 2 = -t.a*x 0 + t.b*x 1 + x 2 + t.i*x 3 - t.j*x 4 + t.k*x 5
  r3 : y 3 = x 3 - t.l*x 5
  r4 : y 4 = x 4 + t.m*x 5
  r5 : y 5 = x 5 - t.n*x 2 + b*x 3 - t.p*x 4

theorem normalized {B : Interaction} {q r : State}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits (0x766d10420,0x544d00400) B)
    (eq : ∀ i, perCapita B r q i = 0) :
    ∃ (t : Gains) (u b : ℝ), Nonneg t ∧ 0 ≤ u ∧ 0 ≤ b ∧ ∀ S,
      Rows t u b (fun i => (q - formalFace B r S) (label i))
        (fun i => rho B r S (label i)) := by
  obtain ⟨s,hn,hu,hb⟩ := extract diag fit
  refine ⟨_,_,_,hn,hu,hb,fun S => ?_⟩
  have full := expanded eq S
  constructor
  · rw [full,row,s.diag,s.z01]
    dsimp only [gains]
    ring
  · rw [full,row,s.diag,s.z10,s.z14]
    dsimp only [gains]
    ring
  · rw [full,row,s.diag]
    dsimp only [gains]
    ring
  · rw [full,row,s.diag,s.z30,s.z31,s.z32,s.z34]
    dsimp only [gains]
    ring
  · rw [full,row,s.diag,s.z40,s.z41,s.z42,s.z43]
    dsimp only [gains]
    ring
  · rw [full,row,s.diag,s.z50,s.z51]
    dsimp only [gains]
    ring

open Lean Elab Command in
run_cmd do
  for decl in #[``normalized] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Portfolio421Resident
