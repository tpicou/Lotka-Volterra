import Maths.SixSpeciesClassification.Hybrid.PortfolioFourResident
import Maths.SixSpeciesClassification.Hybrid.EightSharedLaw

/-! Common residual coordinates on eight faces at 551, 554, 1340, 1726 and 751.
Every matrix is scaled by its diagonal magnitude and its own positive
equilibrium. Missing edges give zero coefficients. Feasibility is used
at four occupied faces only, and resident equations hold at zero weight. -/
namespace Maths.SixSpeciesClassification.Hybrid.PortfolioFive26Resident

open Maths.Counterexample
open ProfileAFormalFaces (formalFace formalFace_absent formalRate_resident_of_principal)
open ProfileARowCertificates (maskFace)

noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

inductive Point | p551 | p554 | p1340 | p1726 | p751 deriving DecidableEq

def key : Point → ℕ × ℕ
  | .p551 => (0x5edda0810,0x125d00800)
  | .p554 => (0x7e7590420,0x4c2490000)
  | .p1340 => (0x5eac72420,0x62c60000)
  | .p1726 => (0x665cb1620,0x440c90000)
  | .p751 => (0x74bcb0210,0x700480010)

def label : Point → Species → Species
  | .p551 => ![2,1,5,3,0,4]
  | .p554 => ![1,2,4,3,0,5]
  | .p1340 => ![0,2,5,3,1,4]
  | .p1726 => ![1,2,4,3,0,5]
  | .p751 => ![2,0,4,5,1,3]

private def back : Point → Species → Species
  | .p551 => ![4,1,0,3,5,2]
  | .p554 => ![4,0,1,3,2,5]
  | .p1340 => ![0,4,1,3,5,2]
  | .p1726 => ![4,0,1,3,2,5]
  | .p751 => ![1,4,0,5,2,3]

private def perm (pt : Point) : Equiv.Perm Species :=
  ⟨label pt, back pt,
    show ∀ i, back pt (label pt i) = i from by cases pt <;> decide +kernel,
    show ∀ i, label pt (back pt i) = i from by cases pt <;> decide +kernel⟩

/-- Common mask to original face. Only the eight listed masks are used. -/
def slot (pt : Point) (m : ℕ) : Face :=
  maskFace (match pt, m with
    | .p551, 6 => 34
    | .p551, 22 => 35
    | .p551, 38 => 50
    | .p551, 37 => 52
    | .p551, 44 => 56
    | .p551, 48 => 17
    | .p551, 49 => 21
    | .p551, 52 => 49
    | .p554, 6 => 20
    | .p554, 22 => 21
    | .p554, 38 => 52
    | .p554, 37 => 50
    | .p554, 44 => 56
    | .p554, 48 => 33
    | .p554, 49 => 35
    | .p554, 52 => 49
    | .p1340, 6 => 36
    | .p1340, 22 => 38
    | .p1340, 38 => 52
    | .p1340, 37 => 49
    | .p1340, 44 => 56
    | .p1340, 48 => 18
    | .p1340, 49 => 19
    | .p1340, 52 => 50
    | .p1726, 6 => 20
    | .p1726, 22 => 21
    | .p1726, 38 => 52
    | .p1726, 37 => 50
    | .p1726, 44 => 56
    | .p1726, 48 => 33
    | .p1726, 49 => 35
    | .p1726, 52 => 49
    | .p751, 6 => 17
    | .p751, 22 => 19
    | .p751, 38 => 25
    | .p751, 37 => 28
    | .p751, 44 => 56
    | .p751, 48 => 10
    | .p751, 49 => 14
    | .p751, 52 => 26
    | _, _ => 0)

def group (pt : Point) : Finset Face :=
  {slot pt 6, slot pt 22, slot pt 38, slot pt 37,
   slot pt 44, slot pt 48, slot pt 49, slot pt 52}

structure Gains where
  u : ℝ
  e : ℝ
  d : ℝ
  f : ℝ
  r : ℝ
  j : ℝ
  a : ℝ
  b : ℝ
  i : ℝ
  k : ℝ
  l : ℝ
  g : ℝ
  t : ℝ
  q : ℝ
  m : ℝ
  h : ℝ
  n : ℝ
  s : ℝ
  p : ℝ

structure Good (g : Gains) : Prop where
  u : 0 ≤ g.u
  e : 0 ≤ g.e
  d : 0 ≤ g.d
  f : 0 ≤ g.f
  r : 0 ≤ g.r
  j : 0 ≤ g.j
  a : 0 ≤ g.a
  b : 0 ≤ g.b
  i : 0 ≤ g.i
  k : 0 ≤ g.k
  l : 0 ≤ g.l
  g_nonneg : 0 ≤ g.g
  t : 0 ≤ g.t
  q : 0 ≤ g.q
  m : 0 ≤ g.m
  h : 0 ≤ g.h
  n : 0 ≤ g.n
  s : 0 ≤ g.s
  p : 0 ≤ g.p
  rh : (g.r = 0 ∧ g.j = 0) ∨ (g.h = 0 ∧ g.q = 0)
  js : g.j = 0 ∨ g.s = 0
  ge : g.g = 0 ∨ (g.u = 0 ∧ g.e = 0)

def z0 (g : Gains) (x : State) : ℝ := x 0 + g.u*x 2 + g.e*x 5 + g.d*x 3
def z1 (g : Gains) (x : State) : ℝ := x 1 - g.f*x 2 - g.r*x 3 - g.j*x 5
def z2 (g : Gains) (x : State) : ℝ := -g.a*x 0 + g.b*x 1 + x 2 + g.i*x 3 + g.k*x 5
def z3 (g : Gains) (x : State) : ℝ := x 3 - g.l*x 5 - g.g*x 0
def z4 (g : Gains) (x : State) : ℝ := x 4 - g.t*x 2 - g.q*x 1 + g.m*x 5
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
  ⟨C 0 2,C 0 5,C 0 3,-C 1 2,-C 1 3,-C 1 5,-C 2 0,C 2 1,C 2 3,C 2 5,-C 3 5,-C 3 0,-C 4 2,-C 4 1,C 4 5,-C 5 1,-C 5 2,C 5 3,-C 5 4⟩

private structure Sparse (C : Interaction) : Prop where
  diag : ∀ i, C i i = 1
  z01 : C 0 1 = 0
  z04 : C 0 4 = 0
  z10 : C 1 0 = 0
  z14 : C 1 4 = 0
  z24 : C 2 4 = 0
  z31 : C 3 1 = 0
  z32 : C 3 2 = 0
  z34 : C 3 4 = 0
  z40 : C 4 0 = 0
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
  have negzero (i j : Species) (h : sign i j = 0) : -M pt B q i j = 0 :=
    neg_eq_zero.mpr (zero i j h)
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
      zero 0 4 (by dsimp only [sign]; cases pt <;> decide +kernel),
      zero 1 0 (by dsimp only [sign]; cases pt <;> decide +kernel),
      zero 1 4 (by dsimp only [sign]; cases pt <;> decide +kernel),
      zero 2 4 (by dsimp only [sign]; cases pt <;> decide +kernel),
      zero 3 1 (by dsimp only [sign]; cases pt <;> decide +kernel),
      zero 3 2 (by dsimp only [sign]; cases pt <;> decide +kernel),
      zero 3 4 (by dsimp only [sign]; cases pt <;> decide +kernel),
      zero 4 0 (by dsimp only [sign]; cases pt <;> decide +kernel),
      zero 4 3 (by dsimp only [sign]; cases pt <;> decide +kernel),
      zero 5 0 (by dsimp only [sign]; cases pt <;> decide +kernel)⟩
  · refine ⟨loss 0 2 (by dsimp only [sign]; cases pt <;> decide +kernel),
      loss 0 5 (by dsimp only [sign]; cases pt <;> decide +kernel),
      loss 0 3 (by dsimp only [sign]; cases pt <;> decide +kernel),
      gain 1 2 (by dsimp only [sign]; cases pt <;> decide +kernel),
      gain 1 3 (by dsimp only [sign]; cases pt <;> decide +kernel),
      gain 1 5 (by dsimp only [sign]; cases pt <;> decide +kernel),
      gain 2 0 (by dsimp only [sign]; cases pt <;> decide +kernel),
      loss 2 1 (by dsimp only [sign]; cases pt <;> decide +kernel),
      loss 2 3 (by dsimp only [sign]; cases pt <;> decide +kernel),
      loss 2 5 (by dsimp only [sign]; cases pt <;> decide +kernel),
      gain 3 5 (by dsimp only [sign]; cases pt <;> decide +kernel),
      gain 3 0 (by dsimp only [sign]; cases pt <;> decide +kernel),
      gain 4 2 (by dsimp only [sign]; cases pt <;> decide +kernel),
      gain 4 1 (by dsimp only [sign]; cases pt <;> decide +kernel),
      loss 4 5 (by dsimp only [sign]; cases pt <;> decide +kernel),
      gain 5 1 (by dsimp only [sign]; cases pt <;> decide +kernel),
      gain 5 2 (by dsimp only [sign]; cases pt <;> decide +kernel),
      loss 5 3 (by dsimp only [sign]; cases pt <;> decide +kernel),
      gain 5 4 (by dsimp only [sign]; cases pt <;> decide +kernel),
      ?_,?_,?_⟩
    · cases pt
      · exact Or.inr ⟨negzero 5 1 (by dsimp only [sign]; decide +kernel), negzero 4 1 (by dsimp only [sign]; decide +kernel)⟩
      · exact Or.inr ⟨negzero 5 1 (by dsimp only [sign]; decide +kernel), negzero 4 1 (by dsimp only [sign]; decide +kernel)⟩
      · exact Or.inl ⟨negzero 1 3 (by dsimp only [sign]; decide +kernel), negzero 1 5 (by dsimp only [sign]; decide +kernel)⟩
      · exact Or.inl ⟨negzero 1 3 (by dsimp only [sign]; decide +kernel), negzero 1 5 (by dsimp only [sign]; decide +kernel)⟩
      · exact Or.inr ⟨negzero 5 1 (by dsimp only [sign]; decide +kernel), negzero 4 1 (by dsimp only [sign]; decide +kernel)⟩
    · cases pt
      · exact Or.inl (negzero 1 5 (by dsimp only [sign]; decide +kernel))
      · exact Or.inr (zero 5 3 (by dsimp only [sign]; decide +kernel))
      · exact Or.inl (negzero 1 5 (by dsimp only [sign]; decide +kernel))
      · exact Or.inl (negzero 1 5 (by dsimp only [sign]; decide +kernel))
      · exact Or.inl (negzero 1 5 (by dsimp only [sign]; decide +kernel))
    · cases pt
      · exact Or.inl (negzero 3 0 (by dsimp only [sign]; decide +kernel))
      · exact Or.inl (negzero 3 0 (by dsimp only [sign]; decide +kernel))
      · exact Or.inl (negzero 3 0 (by dsimp only [sign]; decide +kernel))
      · exact Or.inr ⟨zero 0 2 (by dsimp only [sign]; decide +kernel), zero 0 5 (by dsimp only [sign]; decide +kernel)⟩
      · exact Or.inr ⟨zero 0 2 (by dsimp only [sign]; decide +kernel), zero 0 5 (by dsimp only [sign]; decide +kernel)⟩

private def linear (C : Interaction) (x : State) (i : Species) : ℝ :=
  C i 0 * x 0 + (C i 1 * x 1 + (C i 2 * x 2 + (C i 3 * x 3 + (C i 4 * x 4 + C i 5 * x 5))))

private theorem rows {C : Interaction} (s : Sparse C) (x : State) (i : Species) :
    linear C x i = row (gains C) x i := by
  have split : ∀ j : Species, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide +kernel
  rcases split i with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [r0,linear,s.diag,s.z01,s.z04]
    dsimp only [z0,gains]
    ring
  · rw [r1,linear,s.diag,s.z10,s.z14]
    dsimp only [z1,gains]
    ring
  · rw [r2,linear,s.diag,s.z24]
    dsimp only [z2,gains]
    ring
  · rw [r3,linear,s.diag,s.z31,s.z32,s.z34]
    dsimp only [z3,gains]
    ring
  · rw [r4,linear,s.diag,s.z40,s.z43]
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
  live22 : 0 < w 22 → x 22 4 < 1
  live37 : 0 < w 37 → x 37 0 < 1
  live44 : 0 < w 44 → x 44 3 < 1
  live52 : 0 < w 52 → x 52 4 < 1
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
    (physical : ∀ S, 0 < w S → feasible B r S)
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
  have live (m : ℕ) (i : Species) (hi : label pt i ∈ slot pt m) (hit : 0 < v m) : x m i < 1 := by
    have hp := physical (slot pt m) hit (label pt i) hi
    dsimp only [x,residual,Pi.sub_apply]
    rw [div_lt_iff₀ (hq (label pt i)), one_mul]
    exact sub_lt_self _ hp
  refine ⟨g,v,x,good,fun m => nn _,?_,
    live 22 4 (by cases pt <;> decide +kernel),live 37 0 (by cases pt <;> decide +kernel),
    live 44 3 (by cases pt <;> decide +kernel),live 52 4 (by cases pt <;> decide +kernel),
    ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
end Maths.SixSpeciesClassification.Hybrid.PortfolioFive26Resident
