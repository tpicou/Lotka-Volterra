import Maths.SixSpeciesClassification.Hybrid.WallOptional
import Maths.SixSpeciesClassification.SaturatedCompensation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common driver may feed both rows of the antagonistic pair.
Only explicit inequalities on the raw coefficients are used. -/
namespace Maths.SixSpeciesClassification.Hybrid.WallDriven
open Maths.Counterexample
open ProfileAFormalFaces (formalFace formalRate formalFace_absent
  formalRate_resident_of_principal)
open Coverage.Points (Key)
open CondensedFacetRules (pattern)
noncomputable section
set_option maxHeartbeats 1600000

abbrev Label := Equiv.Perm Species

def label532 : Label :=
  ⟨![1,2,0,4,5,3],![2,0,1,5,3,4],by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩

def label208 : Label :=
  ⟨![2,0,1,4,5,3],![1,2,0,5,3,4],by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩

abbrev coeff (p : Label) (B : Interaction) (i j : Species) := B (p i) (p j)
abbrev x (p : Label) (B : Interaction) (r : State) (S : Face) (i : Species) :=
  formalFace B r S (p i)
abbrev f (p : Label) (B : Interaction) (r : State) (S : Face) (i : Species) :=
  rate B r S (p i)

structure Rows (p : Label) (B : Interaction) : Prop where
  z01 : coeff p B 0 1 = 0
  z02 : coeff p B 0 2 = 0
  p03 : 0 ≤ coeff p B 0 3
  n04 : coeff p B 0 4 ≤ 0
  z10 : coeff p B 1 0 = 0
  z12 : coeff p B 1 2 = 0
  p13 : 0 ≤ coeff p B 1 3
  p14 : 0 ≤ coeff p B 1 4
  p40 : 0 ≤ coeff p B 4 0
  z41 : coeff p B 4 1 = 0
  z42 : coeff p B 4 2 = 0
  p43 : 0 ≤ coeff p B 4 3
  z50 : coeff p B 5 0 = 0
  z51 : coeff p B 5 1 = 0
  z52 : coeff p B 5 2 = 0
  z53 : coeff p B 5 3 = 0
  p54 : 0 ≤ coeff p B 5 4

def layout (p : Label) (k : Key) : Bool :=
  let a := fun i j => pattern k.1 k.2 (p i) (p j)
  decide (a 0 1 = 0 ∧ a 0 2 = 0 ∧ a 0 3 = 1 ∧ a 0 4 = 2 ∧
    a 1 0 = 0 ∧ a 1 2 = 0 ∧ a 1 3 = 1 ∧ (a 1 4 = 0 ∨ a 1 4 = 1) ∧
    a 4 0 = 1 ∧ a 4 1 = 0 ∧ a 4 2 = 0 ∧ a 4 3 = 1 ∧
    a 5 0 = 0 ∧ a 5 1 = 0 ∧ a 5 2 = 0 ∧ a 5 3 = 0 ∧ a 5 4 = 1)

theorem layouts :
    layout label532 (0x7e6150810,0x4c0050000) = true ∧
    layout label532 (0x6a6950810,0x480850000) = true ∧
    layout label208 (0x7a58a0410,0x580880010) = true := by
  decide +kernel

theorem rows_of_fits {p : Label} {k : Key} {B : Interaction} (ok : layout p k = true)
    (fit : WallOptional.Fits k B) : Rows p B := by
  simp only [layout,decide_eq_true_eq] at ok
  obtain ⟨h01,h02,h03,h04,h10,h12,h13,h14,h40,h41,h42,h43,h50,h51,h52,h53,h54⟩ := ok
  have zero (i j : Species) (h : pattern k.1 k.2 (p i) (p j) = 0) :
      coeff p B i j = 0 := (fit (p i) (p j)).elim id (fun t => t.1 h)
  have pos (i j : Species) (h : pattern k.1 k.2 (p i) (p j) = 1) :
      0 ≤ coeff p B i j := (fit (p i) (p j)).elim (fun z => z.ge) (fun t => (t.2.1 h).le)
  have neg : coeff p B 0 4 ≤ 0 :=
    (fit (p 0) (p 4)).elim (fun z => z.le) (fun t => (t.2.2 h04).le)
  exact ⟨zero 0 1 h01,zero 0 2 h02,pos 0 3 h03,neg,zero 1 0 h10,zero 1 2 h12,
    pos 1 3 h13,h14.elim (fun t => (zero 1 4 t).ge) (pos 1 4),pos 4 0 h40,
    zero 4 1 h41,zero 4 2 h42,pos 4 3 h43,zero 5 0 h50,zero 5 1 h51,
    zero 5 2 h52,zero 5 3 h53,pos 5 4 h54⟩

variable {p : Label} {B : Interaction} {r : State}

theorem expanded (p : Label) (B : Interaction) (r : State) (S : Face) (i : Species) :
    f p B r S i = r (p i) + (coeff p B i 0 * x p B r S 0 +
      (coeff p B i 1 * x p B r S 1 + (coeff p B i 2 * x p B r S 2 +
      (coeff p B i 3 * x p B r S 3 + (coeff p B i 4 * x p B r S 4 +
        coeff p B i 5 * x p B r S 5))))) := by
  change r (p i) + (∑ j, B (p i) j * formalFace B r S j) = _
  rw [← Equiv.sum_comp p (fun j => B (p i) j * formalFace B r S j)]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rfl

theorem absent (S : Face) (i : Species) (h : p i ∉ S) : x p B r S i = 0 :=
  formalFace_absent B r S (p i) h

theorem resident (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (S : Face) (i : Species) (h : p i ∈ S) : f p B r S i = 0 :=
  formalRate_resident_of_principal B r principal S (p i) h

theorem zero (row : Rows p B) (r : State) (S : Face) (no : p 5 ∉ S) :
    f p B r S 0 = r (p 0) + coeff p B 0 0 * x p B r S 0 +
      coeff p B 0 3 * x p B r S 3 + coeff p B 0 4 * x p B r S 4 := by
  rw [expanded,row.z01,row.z02,absent S 5 no]
  ring

theorem one (row : Rows p B) (r : State) (S : Face) (no : p 5 ∉ S) :
    f p B r S 1 = r (p 1) + coeff p B 1 1 * x p B r S 1 +
      coeff p B 1 3 * x p B r S 3 + coeff p B 1 4 * x p B r S 4 := by
  rw [expanded,row.z10,row.z12,absent S 5 no]
  ring

theorem four (row : Rows p B) (r : State) (S : Face) (no : p 5 ∉ S) :
    f p B r S 4 = r (p 4) + coeff p B 4 0 * x p B r S 0 +
      coeff p B 4 3 * x p B r S 3 + coeff p B 4 4 * x p B r S 4 := by
  rw [expanded,row.z41,row.z42,absent S 5 no]
  ring

theorem five (row : Rows p B) (r : State) (S : Face) (no : p 5 ∉ S) :
    f p B r S 5 = r (p 5) + coeff p B 5 4 * x p B r S 4 := by
  rw [expanded,row.z50,row.z51,row.z52,row.z53,absent S 5 no]
  ring

def Covered (p : Label) (B : Interaction) (r : State) (S : Face) : Prop :=
  (p 1 ∈ S ∧ p 4 ∉ S ∧ p 5 ∉ S) ∨
  (p 0 ∉ S ∧ p 4 ∈ S ∧ p 5 ∉ S) ∨
  (0 ≤ f p B r S 0 ∧ 0 ≤ f p B r S 4 ∧ 0 ≤ f p B r S 5)

theorem not_saturated (row : Rows p B)
    (diag : ∀ i, B i i < 0) (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (w : Face → ℝ) (nn : ∀ S, 0 ≤ w S)
    (physical : ∀ S, 0 < w S → feasible B r S)
    (covered : ∀ S, 0 < w S → Covered p B r S)
    (U W : Face)
    (u1 : p 1 ∈ U) (u0 : p 0 ∉ U) (u4 : p 4 ∉ U) (u5 : p 5 ∉ U)
    (fu : feasible B r U) (low : f p B r U 4 ≤ 0)
    (mass : 0 < w W) (w0 : p 0 ∈ W) (w4 : p 4 ∈ W)
    (w1 : p 1 ∉ W) (w5 : p 5 ∉ W)
    (fall : p 3 ∉ W ∨ f p B r W 1 ≤ 0)
    (rise : 0 < f p B r W 5) (h5 : r (p 5) ≤ 0) :
    ¬ ∀ i, (∑ S, w S * rate B r S i) ≤ 0 := by
  let d := -coeff p B 0 0
  let e := -coeff p B 4 4
  let A := coeff p B 4 0
  let G := coeff p B 4 3
  let b := coeff p B 0 3
  let s := -coeff p B 0 4
  let E := coeff p B 5 4
  let z := -r (p 5)
  let t := x p B r W 3
  let μ := (d * e + A * s) * x p B r W 4
  have hd : 0 < d := neg_pos.mpr (diag (p 0))
  have he : 0 < e := neg_pos.mpr (diag (p 4))
  have hA : 0 ≤ A := row.p40
  have hs : 0 ≤ s := neg_nonneg.mpr row.n04
  have hz : 0 ≤ z := neg_nonneg.mpr h5
  have hμ : 0 < μ := mul_pos (add_pos_of_pos_of_nonneg (mul_pos hd he)
    (mul_nonneg hA hs)) (physical W mass (p 4) w4)
  have compare (S : Face) (fs : feasible B r S)
      (i : p 1 ∈ S) (k : p 4 ∉ S) (no : p 5 ∉ S) : t ≤ x p B r S 3 := by
    rcases fall with miss | fall
    · change x p B r W 3 ≤ x p B r S 3
      rw [absent W 3 miss]
      by_cases h : p 3 ∈ S
      · exact (fs (p 3) h).le
      · exact (absent (B := B) (r := r) S 3 h).ge
    rw [one row r W w5,absent W 1 w1] at fall
    have q := resident (r := r) principal S 1 i
    rw [one row r S no,absent S 4 k] at q
    have neg : coeff p B 1 1 * x p B r S 1 < 0 :=
      mul_neg_of_neg_of_pos (diag (p 1)) (fs (p 1) i)
    have boost : 0 ≤ coeff p B 1 4 * x p B r W 4 :=
      mul_nonneg row.p14 (physical W mass (p 4) w4).le
    by_contra! lt
    have le : coeff p B 1 3 * x p B r S 3 ≤ coeff p B 1 3 * x p B r W 3 :=
      mul_le_mul_of_nonneg_left lt.le row.p13
    linarith only [q,neg,boost,le,fall]
  rw [four row r U u5,absent U 0 u0,absent U 4 u4] at low
  have anchor : r (p 4) + G * t ≤ 0 := by
    have le : G * t ≤ G * x p B r U 3 :=
      mul_le_mul_of_nonneg_left (compare U fu u1 u4 u5) row.p43
    dsimp only [G] at le ⊢
    linarith only [low,le]
  have wzero := resident (r := r) principal W 0 w0
  have wfour := resident (r := r) principal W 4 w4
  rw [zero row r W w5] at wzero
  rw [four row r W w5] at wfour
  have identity : μ = A * (r (p 0) + b * t) + d * (r (p 4) + G * t) := by
    dsimp only [μ,t,d,e,A,s,b,G]
    linarith only [congrArg (fun y : ℝ => coeff p B 4 0 * y) wzero,
      congrArg (fun y : ℝ => -coeff p B 0 0 * y) wfour]
  have bound : μ ≤ A * (r (p 0) + b * t) := by
    rw [identity]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hd.le anchor)
  have rz := rise
  rw [five row r W w5] at rz
  have comp : A * s * z ≤ μ * E := by
    calc
      A * s * z ≤ A * s * (E * x p B r W 4) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hA hs)
        dsimp only [E,z]
        linarith only [rz]
      _ ≤ (d * e + A * s) * (E * x p B r W 4) := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (mul_nonneg hd.le he.le))
        (mul_nonneg row.p54 (physical W mass (p 4) w4).le)
      _ = μ * E := by dsimp only [μ]; ring
  let L := fun S => A * z * f p B r S 0 + d * z * f p B r S 4 + μ * f p B r S 5
  have strictly : 0 < L W := by
    dsimp only [L]
    rw [resident principal W 0 w0,resident principal W 4 w4,
      mul_zero,mul_zero,add_zero,zero_add]
    exact mul_pos hμ rise
  have nonneg (S : Face) (massS : 0 < w S) : 0 ≤ L S := by
    have fs := physical S massS
    rcases covered S massS with ⟨i,k,no⟩ | ⟨i,j,no⟩ | ⟨a,c,g⟩
    · have idL : L S = z * (d * G + A * b) * (x p B r S 3 - t) := by
        dsimp only [L]
        rw [zero row r S no,four row r S no,five row r S no,absent S 4 k,identity]
        dsimp only [d,A,G,b,z]
        ring
      rw [idL]
      exact mul_nonneg (mul_nonneg hz (add_nonneg (mul_nonneg hd.le row.p43)
        (mul_nonneg hA row.p03))) (sub_nonneg.mpr (compare S fs i k no))
    · have q := resident (r := r) principal S 4 j
      rw [four row r S no,absent S 0 i] at q
      have gt : t ≤ x p B r S 3 := by
        by_contra! lt
        have le : G * x p B r S 3 ≤ G * t := mul_le_mul_of_nonneg_left lt.le row.p43
        have neg : coeff p B 4 4 * x p B r S 4 < 0 :=
          mul_neg_of_neg_of_pos (diag (p 4)) (fs (p 4) j)
        have a' := anchor
        dsimp only [G] at le a'
        linarith only [le,a',q,neg]
      have idL : L S = (A * (r (p 0) + b * t) - μ) * z +
          A * z * b * (x p B r S 3 - t) + (μ * E - A * s * z) * x p B r S 4 := by
        dsimp only [L]
        rw [resident principal S 4 j,zero row r S no,absent S 0 i,five row r S no]
        dsimp only [A,b,z,s,E]
        ring
      rw [idL]
      exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr bound) hz)
        (mul_nonneg (mul_nonneg (mul_nonneg hA hz) row.p03) (sub_nonneg.mpr gt)))
        (mul_nonneg (sub_nonneg.mpr comp) (fs (p 4) j).le)
    · exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hA hz) a)
        (mul_nonneg (mul_nonneg hd.le hz) c)) (mul_nonneg hμ.le g)
  intro sat
  have mean : (∑ S, w S * L S) ≤ 0 := by
    calc
      _ = A * z * (∑ S, w S * f p B r S 0) + d * z * (∑ S, w S * f p B r S 4)
          + μ * (∑ S, w S * f p B r S 5) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro S _
        dsimp only [L]
        ring
      _ ≤ 0 := add_nonpos (add_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hA hz) (sat (p 0)))
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hd.le hz) (sat (p 4))))
        (mul_nonpos_of_nonneg_of_nonpos hμ.le (sat (p 5)))
  obtain ⟨S,pos,neg⟩ := SaturatedCompensation.exists_negative_of_positive_weighted_rate
    w L nn mean W mass strictly
  exact neg.not_ge (nonneg S pos)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``layouts,``rows_of_fits,``not_saturated] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.WallDriven
