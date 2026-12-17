import Maths.SixSpeciesClassification.Hybrid.PortfolioFourResident
import Maths.SixSpeciesClassification.Hybrid.EightLaw

/-! Put the eight formal faces at 43, 72 and 67 into common coordinates.
The ith row is divided by the product of the positive diagonal speed
and qᵢ. The jth residual is divided by qⱼ. Optional interactions may
vanish. No positivity of any formal resident value is assumed. -/
namespace Maths.SixSpeciesClassification.Hybrid.PortfolioEightResident

open Maths.Counterexample
open ProfileAFormalFaces (formalFace formalFace_absent formalRate_resident_of_principal)
open ProfileARowCertificates (maskFace)

noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

inductive Point | p43 | p72 | p67 deriving DecidableEq

def key : Point → ℕ × ℕ
  | .p43 => (0x5eec10820,0xa6c00020)
  | .p72 => (0x5eac30420,0x4c2430000)
  | .p67 => (0x766c10420,0x64800400)

/-- Original point label for each common coordinate. -/
def label : Point → Species → Species
  | .p43 => ![1,0,5,3,2,4]
  | .p72 => ![1,3,4,2,0,5]
  | .p67 => ![0,3,5,1,2,4]

private def back : Point → Species → Species
  | .p43 => ![1,0,4,3,5,2]
  | .p72 => ![4,0,3,1,2,5]
  | .p67 => ![0,3,4,1,5,2]

private def perm (pt : Point) : Equiv.Perm Species :=
  ⟨label pt, back pt,
    show ∀ i, back pt (label pt i) = i from by cases pt <;> decide +kernel,
    show ∀ i, label pt (back pt i) = i from by cases pt <;> decide +kernel⟩

/-- Common mask to original face. Only the eight listed masks are used. -/
def slot (pt : Point) (m : ℕ) : Face :=
  maskFace (match pt, m with
    | .p43, 6 => 33
    | .p43, 22 => 37
    | .p43, 38 => 49
    | .p43, 37 => 50
    | .p43, 44 => 56
    | .p43, 48 => 20
    | .p43, 49 => 22
    | .p43, 52 => 52
    | .p72, 6 => 24
    | .p72, 22 => 25
    | .p72, 38 => 56
    | .p72, 37 => 50
    | .p72, 44 => 52
    | .p72, 48 => 33
    | .p72, 49 => 35
    | .p72, 52 => 49
    | .p67, 6 => 40
    | .p67, 22 => 44
    | .p67, 38 => 56
    | .p67, 37 => 49
    | .p67, 44 => 50
    | .p67, 48 => 20
    | .p67, 49 => 21
    | .p67, 52 => 52
    | _, _ => 0)

def group (pt : Point) : Finset Face :=
  {slot pt 6, slot pt 22, slot pt 38, slot pt 37,
   slot pt 44, slot pt 48, slot pt 49, slot pt 52}

structure Gains where
  u : ℝ
  e : ℝ
  f : ℝ
  a : ℝ
  b : ℝ
  i : ℝ
  k : ℝ
  l : ℝ
  t : ℝ
  m : ℝ
  h : ℝ
  n : ℝ
  s : ℝ
  p : ℝ

structure Good (g : Gains) : Prop where
  u : 0 ≤ g.u
  e : 0 ≤ g.e
  f : 0 ≤ g.f
  a : 0 ≤ g.a
  b : 0 ≤ g.b
  i : 0 ≤ g.i
  k : 0 ≤ g.k
  l : 0 ≤ g.l
  t : 0 ≤ g.t
  m : 0 ≤ g.m
  h : 0 ≤ g.h
  n : 0 ≤ g.n
  s : 0 ≤ g.s
  p : 0 ≤ g.p

def z0 (g : Gains) (x : State) : ℝ := x 0 + g.u*x 2 + g.e*x 5
def z1 (g : Gains) (x : State) : ℝ := x 1 - g.f*x 2
def z2 (g : Gains) (x : State) : ℝ := -g.a*x 0 + g.b*x 1 + x 2 + g.i*x 3 + g.k*x 5
def z3 (g : Gains) (x : State) : ℝ := x 3 - g.l*x 5
def z4 (g : Gains) (x : State) : ℝ := x 4 - g.t*x 2 + g.m*x 5
def z5 (g : Gains) (x : State) : ℝ := x 5 - g.h*x 1 - g.n*x 2 + g.s*x 3 - g.p*x 4

def row (g : Gains) (x : State) : State :=
  ![z0 g x, z1 g x, z2 g x, z3 g x, z4 g x, z5 g x]

theorem r0 (g : Gains) (x : State) : row g x 0 = z0 g x := rfl
theorem r1 (g : Gains) (x : State) : row g x 1 = z1 g x := rfl
theorem r2 (g : Gains) (x : State) : row g x 2 = z2 g x := rfl
theorem r3 (g : Gains) (x : State) : row g x 3 = z3 g x := rfl
theorem r4 (g : Gains) (x : State) : row g x 4 = z4 g x := rfl
theorem r5 (g : Gains) (x : State) : row g x 5 = z5 g x := rfl

private def speed (B : Interaction) (q : State) (i : Species) := -B i i * q i

private def scaled (B : Interaction) (q : State) (i j : Species) :=
  (-B i j * q j) / speed B q i

private def M (pt : Point) (B : Interaction) (q : State) (i j : Species) :=
  scaled B q (label pt i) (label pt j)

private def gains (C : Interaction) : Gains :=
  ⟨C 0 2,C 0 5,-C 1 2,-C 2 0,C 2 1,C 2 3,C 2 5,-C 3 5,-C 4 2,C 4 5,-C 5 1,-C 5 2,C 5 3,-C 5 4⟩

private structure Sparse (C : Interaction) : Prop where
  diag : ∀ i, C i i = 1
  z01 : C 0 1 = 0
  z03 : C 0 3 = 0
  z04 : C 0 4 = 0
  z10 : C 1 0 = 0
  z13 : C 1 3 = 0
  z14 : C 1 4 = 0
  z15 : C 1 5 = 0
  z24 : C 2 4 = 0
  z30 : C 3 0 = 0
  z31 : C 3 1 = 0
  z32 : C 3 2 = 0
  z34 : C 3 4 = 0
  z40 : C 4 0 = 0
  z41 : C 4 1 = 0
  z43 : C 4 3 = 0
  z50 : C 5 0 = 0

private theorem extract (pt : Point) {B : Interaction} {q : State}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits (key pt) B) (hq : ∀ i, 0 < q i) :
    Sparse (M pt B q) ∧ Good (gains (M pt B q)) := by
  have pos (i : Species) : 0 < speed B q i := mul_pos (neg_pos.mpr (diag i)) (hq i)
  let sign (i j : Species) := CondensedFacetRules.pattern (key pt).1 (key pt).2 (label pt i) (label pt j)
  have zero (i j : Species) (h : sign i j = 0) : M pt B q i j = 0 := by
    have z : B (label pt i) (label pt j) = 0 :=
      (fit (label pt i) (label pt j)).elim id (fun g => g.1 h)
    rw [M,scaled,z,neg_zero,zero_mul,zero_div]
  have gain (i j : Species) (h : sign i j = 0 ∨ sign i j = 1) : 0 ≤ -M pt B q i j := by
    have v : 0 ≤ B (label pt i) (label pt j) :=
      (fit (label pt i) (label pt j)).elim (fun z => z.ge)
        (fun g => h.elim (fun z => (g.1 z).ge) (fun p => (g.2.1 p).le))
    exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr v) (hq (label pt j)).le)
      (pos (label pt i)).le)
  have loss (i j : Species) (h : sign i j = 0 ∨ sign i j = 2) : 0 ≤ M pt B q i j := by
    have v : B (label pt i) (label pt j) ≤ 0 :=
      (fit (label pt i) (label pt j)).elim (fun z => z.le)
        (fun g => h.elim (fun z => (g.1 z).le) (fun p => (g.2.2 p).le))
    exact div_nonneg (mul_nonneg (neg_nonneg.mpr v) (hq (label pt j)).le) (pos (label pt i)).le
  constructor
  · exact ⟨fun i => div_self (pos (label pt i)).ne',
      zero 0 1 (by dsimp only [sign]; cases pt <;> decide +kernel),
      zero 0 3 (by dsimp only [sign]; cases pt <;> decide +kernel),
      zero 0 4 (by dsimp only [sign]; cases pt <;> decide +kernel),
      zero 1 0 (by dsimp only [sign]; cases pt <;> decide +kernel),
      zero 1 3 (by dsimp only [sign]; cases pt <;> decide +kernel),
      zero 1 4 (by dsimp only [sign]; cases pt <;> decide +kernel),
      zero 1 5 (by dsimp only [sign]; cases pt <;> decide +kernel),
      zero 2 4 (by dsimp only [sign]; cases pt <;> decide +kernel),
      zero 3 0 (by dsimp only [sign]; cases pt <;> decide +kernel),
      zero 3 1 (by dsimp only [sign]; cases pt <;> decide +kernel),
      zero 3 2 (by dsimp only [sign]; cases pt <;> decide +kernel),
      zero 3 4 (by dsimp only [sign]; cases pt <;> decide +kernel),
      zero 4 0 (by dsimp only [sign]; cases pt <;> decide +kernel),
      zero 4 1 (by dsimp only [sign]; cases pt <;> decide +kernel),
      zero 4 3 (by dsimp only [sign]; cases pt <;> decide +kernel),
      zero 5 0 (by dsimp only [sign]; cases pt <;> decide +kernel)⟩
  · exact ⟨loss 0 2 (by dsimp only [sign]; cases pt <;> decide +kernel),
      loss 0 5 (by dsimp only [sign]; cases pt <;> decide +kernel),
      gain 1 2 (by dsimp only [sign]; cases pt <;> decide +kernel),
      gain 2 0 (by dsimp only [sign]; cases pt <;> decide +kernel),
      loss 2 1 (by dsimp only [sign]; cases pt <;> decide +kernel),
      loss 2 3 (by dsimp only [sign]; cases pt <;> decide +kernel),
      loss 2 5 (by dsimp only [sign]; cases pt <;> decide +kernel),
      gain 3 5 (by dsimp only [sign]; cases pt <;> decide +kernel),
      gain 4 2 (by dsimp only [sign]; cases pt <;> decide +kernel),
      loss 4 5 (by dsimp only [sign]; cases pt <;> decide +kernel),
      gain 5 1 (by dsimp only [sign]; cases pt <;> decide +kernel),
      gain 5 2 (by dsimp only [sign]; cases pt <;> decide +kernel),
      loss 5 3 (by dsimp only [sign]; cases pt <;> decide +kernel),
      gain 5 4 (by dsimp only [sign]; cases pt <;> decide +kernel)⟩

private def linear (C : Interaction) (x : State) (i : Species) : ℝ :=
  C i 0 * x 0 + (C i 1 * x 1 + (C i 2 * x 2 + (C i 3 * x 3 + (C i 4 * x 4 + C i 5 * x 5))))

private theorem rows {C : Interaction} (s : Sparse C) (x : State) (i : Species) :
    linear C x i = row (gains C) x i := by
  have split : ∀ j : Species, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide +kernel
  rcases split i with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [r0,linear,s.diag,s.z01,s.z03,s.z04]
    dsimp only [z0,gains]
    ring
  · rw [r1,linear,s.diag,s.z10,s.z13,s.z14,s.z15]
    dsimp only [z1,gains]
    ring
  · rw [r2,linear,s.diag,s.z24]
    dsimp only [z2,gains]
    ring
  · rw [r3,linear,s.diag,s.z30,s.z31,s.z32,s.z34]
    dsimp only [z3,gains]
    ring
  · rw [r4,linear,s.diag,s.z40,s.z41,s.z43]
    dsimp only [z4,gains]
    ring
  · rw [r5,linear,s.diag,s.z50]
    dsimp only [z5,gains]
    ring

private def residual (B : Interaction) (r q : State) (S : Face) (j : Species) :=
  (q - formalFace B r S) j / q j

private theorem expanded (pt : Point) {B : Interaction} {q r : State}
    (hq : ∀ i, 0 < q i) (eq : ∀ i, perCapita B r q i = 0)
    (S : Face) (i : Species) :
    rate B r S (label pt i) / speed B q (label pt i) =
      linear (M pt B q) (fun j => residual B r q S (label pt j)) i := by
  have full (i : Species) : rate B r S i = ∑ j, -B i j * (q - formalFace B r S) j := by
    change r i + ∑ j, B i j * formalFace B r S j = _
    have h : r i + ∑ j, B i j * q j = 0 := eq i
    simp only [Pi.sub_apply,mul_sub,neg_mul,Finset.sum_sub_distrib,Finset.sum_neg_distrib]
    linarith only [h]
  have same (i : Species) : rate B r S i / speed B q i =
      ∑ j, scaled B q i j * residual B r q S j := by
    rw [full,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [scaled,residual,div_mul_eq_mul_div,mul_assoc,mul_comm (q j),div_mul_cancel₀ _ (hq j).ne']
  rw [same,← Equiv.sum_comp (perm pt)
    (fun j => scaled B q (label pt i) j * residual B r q S j)]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl

private theorem list_sum (pt : Point) (w : Face → ℝ) (nn : ∀ S, 0 ≤ w S)
    (support : ∀ S, 0 < w S → S ∈ group pt) (f : Face → ℝ) :
    ∑ S, w S*f S =
      w (slot pt 6)*f (slot pt 6) +
      w (slot pt 22)*f (slot pt 22) +
      w (slot pt 38)*f (slot pt 38) +
      w (slot pt 37)*f (slot pt 37) +
      w (slot pt 44)*f (slot pt 44) +
      w (slot pt 48)*f (slot pt 48) +
      w (slot pt 49)*f (slot pt 49) +
      w (slot pt 52)*f (slot pt 52) := by
  have h : ∑ S ∈ group pt, w S*f S = ∑ S, w S*f S := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro S _ hS
    rw [le_antisymm (not_lt.mp fun hp => hS (support S hp)) (nn S), zero_mul]
  rw [← h, group,
    Finset.sum_insert (by cases pt <;> decide +kernel),
    Finset.sum_insert (by cases pt <;> decide +kernel),
    Finset.sum_insert (by cases pt <;> decide +kernel),
    Finset.sum_insert (by cases pt <;> decide +kernel),
    Finset.sum_insert (by cases pt <;> decide +kernel),
    Finset.sum_insert (by cases pt <;> decide +kernel),
    Finset.sum_insert (by cases pt <;> decide +kernel),
    Finset.sum_singleton]
  simp only [add_assoc]

/-- On each common mask the absent entries are one and the resident
rows vanish, including masks of weight zero. -/
structure Witness (g : Gains) (w : ℕ → ℝ) (x : ℕ → State) : Prop where
  good : Good g
  nn : ∀ m, 0 ≤ w m
  mass : w 6 + w 22 + w 38 + w 37 + w 44 + w 48 + w 49 + w 52 = 1
  f6 : x 6 0 = 1 ∧ z1 g (x 6) = 0 ∧ z2 g (x 6) = 0 ∧ x 6 3 = 1 ∧ x 6 4 = 1 ∧ x 6 5 = 1
  f22 : x 22 0 = 1 ∧ z1 g (x 22) = 0 ∧ z2 g (x 22) = 0 ∧ x 22 3 = 1 ∧ z4 g (x 22) = 0 ∧ x 22 5 = 1
  f38 : x 38 0 = 1 ∧ z1 g (x 38) = 0 ∧ z2 g (x 38) = 0 ∧ x 38 3 = 1 ∧ x 38 4 = 1 ∧ z5 g (x 38) = 0
  f37 : z0 g (x 37) = 0 ∧ x 37 1 = 1 ∧ z2 g (x 37) = 0 ∧ x 37 3 = 1 ∧ x 37 4 = 1 ∧ z5 g (x 37) = 0
  f44 : x 44 0 = 1 ∧ x 44 1 = 1 ∧ z2 g (x 44) = 0 ∧ z3 g (x 44) = 0 ∧ x 44 4 = 1 ∧ z5 g (x 44) = 0
  f48 : x 48 0 = 1 ∧ x 48 1 = 1 ∧ x 48 2 = 1 ∧ x 48 3 = 1 ∧ z4 g (x 48) = 0 ∧ z5 g (x 48) = 0
  f49 : z0 g (x 49) = 0 ∧ x 49 1 = 1 ∧ x 49 2 = 1 ∧ x 49 3 = 1 ∧ z4 g (x 49) = 0 ∧ z5 g (x 49) = 0
  f52 : x 52 0 = 1 ∧ x 52 1 = 1 ∧ z2 g (x 52) = 0 ∧ x 52 3 = 1 ∧ z4 g (x 52) = 0 ∧ z5 g (x 52) = 0
  mean : ∀ i, w 6 * row g (x 6) i +
      w 22 * row g (x 22) i +
      w 38 * row g (x 38) i +
      w 37 * row g (x 37) i +
      w 44 * row g (x 44) i +
      w 48 * row g (x 48) i +
      w 49 * row g (x 49) i +
      w 52 * row g (x 52) i ≤ 0

theorem normalized (pt : Point) {B : Interaction} {q r : State}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits (key pt) B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (hq : ∀ i, 0 < q i) (eq : ∀ i, perCapita B r q i = 0)
    (w : Face → ℝ) (nn : ∀ S, 0 ≤ w S) (total : ∑ S, w S = 1)
    (support : ∀ S, 0 < w S → S ∈ group pt)
    (mean : ∀ i, (∑ S, w S * rate B r S i) ≤ 0) :
    ∃ g v x, Witness g v x := by
  obtain ⟨s,good⟩ := extract pt diag fit hq
  let g := gains (M pt B q)
  let v (m : ℕ) := w (slot pt m)
  let x (m : ℕ) (j : Species) := residual B r q (slot pt m) (label pt j)
  have scale (m : ℕ) (i : Species) : row g (x m) i =
      rate B r (slot pt m) (label pt i) / speed B q (label pt i) :=
    (rows s (x m) i).symm.trans (expanded pt hq eq (slot pt m) i).symm
  have absent (m : ℕ) (i : Species) (hi : label pt i ∉ slot pt m) : x m i = 1 := by
    dsimp only [x,residual]
    rw [Pi.sub_apply,formalFace_absent B r _ _ hi,sub_zero,div_self (hq _).ne']
  have resident (m : ℕ) (i : Species) (hi : label pt i ∈ slot pt m) : row g (x m) i = 0 := by
    have h : rate B r (slot pt m) (label pt i) = 0 :=
      formalRate_resident_of_principal B r principal _ _ hi
    rw [scale,h,zero_div]
  refine ⟨g,v,x,good,fun m => nn _,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have h := list_sum pt w nn support (fun _ => 1)
    simp only [mul_one,total] at h
    exact h.symm
  · exact ⟨absent 6 0 (by cases pt <;> decide +kernel),
      resident 6 1 (by cases pt <;> decide +kernel),
      resident 6 2 (by cases pt <;> decide +kernel),
      absent 6 3 (by cases pt <;> decide +kernel),
      absent 6 4 (by cases pt <;> decide +kernel),
      absent 6 5 (by cases pt <;> decide +kernel)⟩
  · exact ⟨absent 22 0 (by cases pt <;> decide +kernel),
      resident 22 1 (by cases pt <;> decide +kernel),
      resident 22 2 (by cases pt <;> decide +kernel),
      absent 22 3 (by cases pt <;> decide +kernel),
      resident 22 4 (by cases pt <;> decide +kernel),
      absent 22 5 (by cases pt <;> decide +kernel)⟩
  · exact ⟨absent 38 0 (by cases pt <;> decide +kernel),
      resident 38 1 (by cases pt <;> decide +kernel),
      resident 38 2 (by cases pt <;> decide +kernel),
      absent 38 3 (by cases pt <;> decide +kernel),
      absent 38 4 (by cases pt <;> decide +kernel),
      resident 38 5 (by cases pt <;> decide +kernel)⟩
  · exact ⟨resident 37 0 (by cases pt <;> decide +kernel),
      absent 37 1 (by cases pt <;> decide +kernel),
      resident 37 2 (by cases pt <;> decide +kernel),
      absent 37 3 (by cases pt <;> decide +kernel),
      absent 37 4 (by cases pt <;> decide +kernel),
      resident 37 5 (by cases pt <;> decide +kernel)⟩
  · exact ⟨absent 44 0 (by cases pt <;> decide +kernel),
      absent 44 1 (by cases pt <;> decide +kernel),
      resident 44 2 (by cases pt <;> decide +kernel),
      resident 44 3 (by cases pt <;> decide +kernel),
      absent 44 4 (by cases pt <;> decide +kernel),
      resident 44 5 (by cases pt <;> decide +kernel)⟩
  · exact ⟨absent 48 0 (by cases pt <;> decide +kernel),
      absent 48 1 (by cases pt <;> decide +kernel),
      absent 48 2 (by cases pt <;> decide +kernel),
      absent 48 3 (by cases pt <;> decide +kernel),
      resident 48 4 (by cases pt <;> decide +kernel),
      resident 48 5 (by cases pt <;> decide +kernel)⟩
  · exact ⟨resident 49 0 (by cases pt <;> decide +kernel),
      absent 49 1 (by cases pt <;> decide +kernel),
      absent 49 2 (by cases pt <;> decide +kernel),
      absent 49 3 (by cases pt <;> decide +kernel),
      resident 49 4 (by cases pt <;> decide +kernel),
      resident 49 5 (by cases pt <;> decide +kernel)⟩
  · exact ⟨absent 52 0 (by cases pt <;> decide +kernel),
      absent 52 1 (by cases pt <;> decide +kernel),
      resident 52 2 (by cases pt <;> decide +kernel),
      absent 52 3 (by cases pt <;> decide +kernel),
      resident 52 4 (by cases pt <;> decide +kernel),
      resident 52 5 (by cases pt <;> decide +kernel)⟩
  · intro i
    have hp : 0 < speed B q (label pt i) :=
      mul_pos (neg_pos.mpr (diag (label pt i))) (hq (label pt i))
    have h := div_nonpos_of_nonpos_of_nonneg (mean (label pt i)) hp.le
    rw [list_sum pt w nn support (fun S => rate B r S (label pt i))] at h
    simp only [scale,v,← mul_div_assoc,← add_div]
    exact h

open Lean Elab Command in
run_cmd do
  for decl in #[``r0, ``r1, ``r2, ``r3, ``r4, ``r5, ``normalized] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.PortfolioEightResident
