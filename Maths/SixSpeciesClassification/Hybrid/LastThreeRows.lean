import Maths.SixSpeciesClassification.Hybrid.WallDriven
import Maths.SixSpeciesClassification.Hybrid.WallInput
import Mathlib.Tactic.LinearCombination

/-! Common local labels and weak signs for points 212, 680 and 682.
All off-diagonal sign constraints admit zero. Faces always carry their
original labels. Only scalar coordinates are read through the permutation. -/
namespace Maths.SixSpeciesClassification.Hybrid.LastThree
open Maths.Counterexample
open WallDriven (Label coeff x f resident absent expanded)
open Coverage.Points (Key)
open CondensedFacetRules (pattern)
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

def label212 : Label :=
  ⟨![1,3,0,4,5,2],![2,0,5,1,3,4],by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩

def label680 : Label :=
  ⟨![0,1,2,5,4,3],![0,1,2,5,4,3],by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩

def label682 : Label :=
  ⟨![1,0,2,4,5,3],![1,0,2,5,3,4],by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩

structure Rows (p : Label) (B : Interaction) : Prop where
  z01 : coeff p B 0 1 = 0
  z02 : coeff p B 0 2 = 0
  p03 : 0 ≤ coeff p B 0 3
  n04 : coeff p B 0 4 ≤ 0
  z05 : coeff p B 0 5 = 0
  z10 : coeff p B 1 0 = 0
  z12 : coeff p B 1 2 = 0
  p13 : 0 ≤ coeff p B 1 3
  z14 : coeff p B 1 4 = 0
  p15 : 0 ≤ coeff p B 1 5
  z20 : coeff p B 2 0 = 0
  z21 : coeff p B 2 1 = 0
  z23 : coeff p B 2 3 = 0
  z24 : coeff p B 2 4 = 0
  n25 : coeff p B 2 5 ≤ 0
  z30 : coeff p B 3 0 = 0
  n31 : coeff p B 3 1 ≤ 0
  p32 : 0 ≤ coeff p B 3 2
  n34 : coeff p B 3 4 ≤ 0
  z35 : coeff p B 3 5 = 0
  p40 : 0 ≤ coeff p B 4 0
  p41 : 0 ≤ coeff p B 4 1
  z42 : coeff p B 4 2 = 0
  p43 : 0 ≤ coeff p B 4 3
  n45 : coeff p B 4 5 ≤ 0
  z50 : coeff p B 5 0 = 0
  z51 : coeff p B 5 1 = 0
  p52 : 0 ≤ coeff p B 5 2
  z53 : coeff p B 5 3 = 0
  p54 : 0 ≤ coeff p B 5 4

def layout (p : Label) (k : Key) : Bool :=
  let a := fun i j => pattern k.1 k.2 (p i) (p j)
  decide (a 0 1 = 0 ∧ a 0 2 = 0 ∧ (a 0 3 = 0 ∨ a 0 3 = 1) ∧
    (a 0 4 = 0 ∨ a 0 4 = 2) ∧ a 0 5 = 0 ∧ a 1 0 = 0 ∧
    a 1 2 = 0 ∧ (a 1 3 = 0 ∨ a 1 3 = 1) ∧ a 1 4 = 0 ∧
    (a 1 5 = 0 ∨ a 1 5 = 1) ∧ a 2 0 = 0 ∧ a 2 1 = 0 ∧
    a 2 3 = 0 ∧ a 2 4 = 0 ∧ (a 2 5 = 0 ∨ a 2 5 = 2) ∧
    a 3 0 = 0 ∧ (a 3 1 = 0 ∨ a 3 1 = 2) ∧ (a 3 2 = 0 ∨ a 3 2 = 1) ∧
    (a 3 4 = 0 ∨ a 3 4 = 2) ∧ a 3 5 = 0 ∧ (a 4 0 = 0 ∨ a 4 0 = 1) ∧
    (a 4 1 = 0 ∨ a 4 1 = 1) ∧ a 4 2 = 0 ∧ (a 4 3 = 0 ∨ a 4 3 = 1) ∧
    (a 4 5 = 0 ∨ a 4 5 = 2) ∧ a 5 0 = 0 ∧ a 5 1 = 0 ∧
    (a 5 2 = 0 ∨ a 5 2 = 1) ∧ a 5 3 = 0 ∧ (a 5 4 = 0 ∨ a 5 4 = 1))

theorem layouts :
    layout label212 (0x5aac21810,0x480421000) = true ∧
    layout label680 (0x4e91a8810,0x21100800) = true ∧
    layout label682 (0x6a3918810,0x480900010) = true := by
  decide +kernel

theorem rows_of_fits {p : Label} {k : Key} {B : Interaction} (ok : layout p k = true)
    (fit : WallOptional.Fits k B) : Rows p B := by
  simp only [layout,decide_eq_true_eq] at ok
  obtain ⟨h01,h02,h03,h04,h05,h10,h12,h13,h14,h15,h20,h21,h23,h24,h25,h30,h31,h32,h34,h35,h40,h41,h42,h43,h45,h50,h51,h52,h53,h54⟩ := ok
  have zero (i j : Species) (h : pattern k.1 k.2 (p i) (p j) = 0) :
      coeff p B i j = 0 := (fit (p i) (p j)).elim id (fun t => t.1 h)
  have pos (i j : Species) (h : pattern k.1 k.2 (p i) (p j) = 0 ∨
      pattern k.1 k.2 (p i) (p j) = 1) : 0 ≤ coeff p B i j := by
    rcases h with absent | positive
    · exact (zero i j absent).ge
    · exact (fit (p i) (p j)).elim (fun z => z.ge) (fun t => (t.2.1 positive).le)
  have neg (i j : Species) (h : pattern k.1 k.2 (p i) (p j) = 0 ∨
      pattern k.1 k.2 (p i) (p j) = 2) : coeff p B i j ≤ 0 := by
    rcases h with absent | negative
    · exact (zero i j absent).le
    · exact (fit (p i) (p j)).elim (fun z => z.le) (fun t => (t.2.2 negative).le)
  exact ⟨zero 0 1 h01, zero 0 2 h02, pos 0 3 h03, neg 0 4 h04, zero 0 5 h05,
    zero 1 0 h10, zero 1 2 h12, pos 1 3 h13, zero 1 4 h14, pos 1 5 h15,
    zero 2 0 h20, zero 2 1 h21, zero 2 3 h23, zero 2 4 h24, neg 2 5 h25,
    zero 3 0 h30, neg 3 1 h31, pos 3 2 h32, neg 3 4 h34, zero 3 5 h35,
    pos 4 0 h40, pos 4 1 h41, zero 4 2 h42, pos 4 3 h43, neg 4 5 h45,
    zero 5 0 h50, zero 5 1 h51, pos 5 2 h52, zero 5 3 h53, pos 5 4 h54⟩

variable {p : Label} {B : Interaction} {r : State}

theorem zero (row : Rows p B) (r : State) (S : Face) :
    f p B r S 0 = r (p 0) + coeff p B 0 0 * x p B r S 0 + coeff p B 0 3 * x p B r S 3 +
      coeff p B 0 4 * x p B r S 4 := by
  rw [expanded,row.z01,row.z02,row.z05]
  ring

theorem one (row : Rows p B) (r : State) (S : Face) :
    f p B r S 1 = r (p 1) + coeff p B 1 1 * x p B r S 1 + coeff p B 1 3 * x p B r S 3 +
      coeff p B 1 5 * x p B r S 5 := by
  rw [expanded,row.z10,row.z12,row.z14]
  ring

theorem two (row : Rows p B) (r : State) (S : Face) :
    f p B r S 2 = r (p 2) + coeff p B 2 2 * x p B r S 2 + coeff p B 2 5 * x p B r S 5 := by
  rw [expanded,row.z20,row.z21,row.z23,row.z24]
  ring

theorem three (row : Rows p B) (r : State) (S : Face) :
    f p B r S 3 = r (p 3) + coeff p B 3 1 * x p B r S 1 + coeff p B 3 2 * x p B r S 2 +
      coeff p B 3 3 * x p B r S 3 + coeff p B 3 4 * x p B r S 4 := by
  rw [expanded,row.z30,row.z35]
  ring

theorem four (row : Rows p B) (r : State) (S : Face) :
    f p B r S 4 = r (p 4) + coeff p B 4 0 * x p B r S 0 + coeff p B 4 1 * x p B r S 1 +
      coeff p B 4 3 * x p B r S 3 + coeff p B 4 4 * x p B r S 4 +
      coeff p B 4 5 * x p B r S 5 := by
  rw [expanded,row.z42]
  ring

theorem five (row : Rows p B) (r : State) (S : Face) :
    f p B r S 5 = r (p 5) + coeff p B 5 2 * x p B r S 2 + coeff p B 5 4 * x p B r S 4 +
      coeff p B 5 5 * x p B r S 5 := by
  rw [expanded,row.z50,row.z51,row.z53]
  ring

/-- Actual nonnegative weights with physical occupied faces and nonpositive
mean growth. These tests also work for unnormalized weights. -/
structure WeightedFaces (B : Interaction) (r : State) (w : Face → ℝ) : Prop where
  nn : ∀ S, 0 ≤ w S
  physical : ∀ S, 0 < w S → feasible B r S
  mean : ∀ i, (∑ S, w S * rate B r S i) ≤ 0

theorem of_compensated (law : WallInput.Compensated B r) :
    ∃ w, WeightedFaces B r w ∧ (∑ S, w S = 1) ∧
      (∀ S, 0 < w S → WallPortfolio.visible B r S ∧ S ≠ Finset.univ) ∧
      ∃ S T, 0 < w S ∧ 0 < w T ∧ S ≠ T := by
  obtain ⟨w,S,T,nn,mass,hs,ht,diff,used,mean,_⟩ := law
  exact ⟨w,⟨nn,fun U hu => (used U hu).1,mean⟩,mass,
    fun U hu => ⟨(used U hu).2.1,(used U hu).2.2.1⟩,S,T,hs,ht,diff⟩

/-- Either local 17 or local 25. No mass is required at this face. -/
structure Anchor (p : Label) (B : Interaction) (r : State) (W : Face) : Prop where
  phys : feasible B r W
  w0 : p 0 ∈ W
  w1 : p 1 ∉ W
  w2 : p 2 ∉ W
  w4 : p 4 ∈ W
  w5 : p 5 ∉ W
  fall : p 3 ∉ W ∨ f p B r W 1 ≤ 0
  rise : 0 < f p B r W 5

theorem x_nonneg (S : Face) (fs : feasible B r S) (i : Species) :
    0 ≤ x p B r S i := by
  by_cases h : p i ∈ S
  · exact (fs (p i) h).le
  · exact (absent (B := B) (r := r) S i h).ge

theorem compare (row : Rows p B) (diag : ∀ i, B i i < 0)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    {W : Face} (anchor : Anchor p B r W) (S : Face) (fs : feasible B r S)
    (i : p 1 ∈ S) (no : p 5 ∉ S) : x p B r W 3 ≤ x p B r S 3 := by
  rcases anchor.fall with miss | fall
  · rw [absent W 3 miss]
    exact x_nonneg S fs 3
  rw [one row r W,absent W 1 anchor.w1,absent W 5 anchor.w5] at fall
  have eq := resident (r := r) principal S 1 i
  rw [one row r S,absent S 5 no] at eq
  have neg : coeff p B 1 1 * x p B r S 1 < 0 :=
    mul_neg_of_neg_of_pos (diag (p 1)) (fs (p 1) i)
  by_contra! bad
  linarith only [eq,neg,fall,mul_le_mul_of_nonneg_left bad.le row.p13]

open Lean Elab Command in
run_cmd do
  for decl in #[``layouts,``rows_of_fits,``of_compensated,``compare] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree
