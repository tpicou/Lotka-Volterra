import Maths.SixSpeciesClassification.Hybrid.WallOptional

/-! Coordinates and normalized resident equations at point 1896.
The same positive row divisor is used on every face. All sixteen retained
off-diagonal entries can independently vanish. Formal resident equations
hold even at zero weight. Population signs are used only at occupied faces. -/
namespace Maths.SixSpeciesClassification.Hybrid.PortfolioEleven1896Resident
open Maths.Counterexample
open ProfileAFormalFaces (formalFace formalFace_absent formalRate_resident_of_principal)
open ProfileARowCertificates (maskFace)

noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def key : ℕ × ℕ := (0x3edc61a04,0x348001a00)

def label : Species → Species := ![0,1,2,3,4,5]
private def back : Species → Species := ![0,1,2,3,4,5]

private def perm : Equiv.Perm Species :=
  ⟨label, back,
    show ∀ i, back (label i) = i from by decide +kernel,
    show ∀ i, label (back i) = i from by decide +kernel⟩

def slot (m : ℕ) : Face :=
  maskFace (match m with
    | 24 => 24
    | 25 => 25
    | 28 => 28
    | 29 => 29
    | 56 => 56
    | 57 => 57
    | 60 => 60
    | 37 => 37
    | 38 => 38
    | 42 => 42
    | 43 => 43
    | _ => 0)

def group : Finset Face :=
  {slot 24, slot 25, slot 28, slot 29, slot 56, slot 57, slot 60, slot 37, slot 38, slot 42, slot 43}

structure Gains where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  g : ℝ
  h : ℝ
  i : ℝ
  j : ℝ
  k : ℝ
  l : ℝ
  m : ℝ
  n : ℝ
  o : ℝ
  p : ℝ

structure Good (cfs : Gains) : Prop where
  a : 0 ≤ cfs.a
  b : 0 ≤ cfs.b
  c : 0 ≤ cfs.c
  d : 0 ≤ cfs.d
  e : 0 ≤ cfs.e
  f : 0 ≤ cfs.f
  g : 0 ≤ cfs.g
  h : 0 ≤ cfs.h
  i : 0 ≤ cfs.i
  j : 0 ≤ cfs.j
  k : 0 ≤ cfs.k
  l : 0 ≤ cfs.l
  m : 0 ≤ cfs.m
  n : 0 ≤ cfs.n
  o : 0 ≤ cfs.o
  p : 0 ≤ cfs.p

def z0 (g : Gains) (x : State) : ℝ :=
  1 - x 0 - g.a * (x 2 - 1) + g.b * (x 3 - 1) + g.c * (x 4 - 1) - g.d * (x 5 - 1)

def z1 (g : Gains) (x : State) : ℝ :=
  1 - x 1 + g.e * (x 5 - 1)

def z2 (g : Gains) (x : State) : ℝ :=
  1 - x 2 + g.f * (x 0 - 1) + g.g * (x 4 - 1) - g.h * (x 5 - 1)

def z3 (g : Gains) (x : State) : ℝ :=
  1 - x 3 - g.i * (x 1 - 1) - g.j * (x 4 - 1) - g.k * (x 5 - 1)

def z4 (g : Gains) (x : State) : ℝ :=
  1 - x 4 + g.l * (x 3 - 1)

def z5 (g : Gains) (x : State) : ℝ :=
  1 - x 5 - g.m * (x 1 - 1) + g.n * (x 2 - 1) + g.o * (x 3 - 1) + g.p * (x 4 - 1)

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

private def M (B : Interaction) (q : State) (i j : Species) :=
  scaled B q (label i) (label j)

private def gains (C : Interaction) : Gains :=
  ⟨C 0 2,-C 0 3,-C 0 4,C 0 5,-C 1 5,-C 2 0,-C 2 4,C 2 5,C 3 1,C 3 4,C 3 5,-C 4 3,C 5 1,-C 5 2,-C 5 3,-C 5 4⟩

private structure Sparse (C : Interaction) : Prop where
  diag : ∀ i, C i i = 1
  z01 : C 0 1 = 0
  z10 : C 1 0 = 0
  z12 : C 1 2 = 0
  z13 : C 1 3 = 0
  z14 : C 1 4 = 0
  z21 : C 2 1 = 0
  z23 : C 2 3 = 0
  z30 : C 3 0 = 0
  z32 : C 3 2 = 0
  z40 : C 4 0 = 0
  z41 : C 4 1 = 0
  z42 : C 4 2 = 0
  z45 : C 4 5 = 0
  z50 : C 5 0 = 0

private theorem extract {B : Interaction} {q : State}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B) (hq : ∀ i, 0 < q i) :
    Sparse (M B q) ∧ Good (gains (M B q)) := by
  have pos (i : Species) : 0 < speed B q i := mul_pos (neg_pos.mpr (diag i)) (hq i)
  let sign (i j : Species) := CondensedFacetRules.pattern key.1 key.2 (label i) (label j)
  have zero (i j : Species) (h : sign i j = 0) : M B q i j = 0 := by
    have z : B (label i) (label j) = 0 :=
      (fit (label i) (label j)).elim id (fun g => g.1 h)
    rw [M,scaled,z,neg_zero,zero_mul,zero_div]
  have gain (i j : Species) (h : sign i j = 0 ∨ sign i j = 1) : 0 ≤ -M B q i j := by
    have v : 0 ≤ B (label i) (label j) :=
      (fit (label i) (label j)).elim (fun z => z.ge)
        (fun g => h.elim (fun z => (g.1 z).ge) (fun p => (g.2.1 p).le))
    exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr v) (hq (label j)).le)
      (pos (label i)).le)
  have loss (i j : Species) (h : sign i j = 0 ∨ sign i j = 2) : 0 ≤ M B q i j := by
    have v : B (label i) (label j) ≤ 0 :=
      (fit (label i) (label j)).elim (fun z => z.le)
        (fun g => h.elim (fun z => (g.1 z).le) (fun p => (g.2.2 p).le))
    exact div_nonneg (mul_nonneg (neg_nonneg.mpr v) (hq (label j)).le) (pos (label i)).le
  refine ⟨?_,?_⟩
  · exact ⟨fun i => div_self (pos (label i)).ne',
      zero 0 1 (by dsimp only [sign]; decide +kernel),
      zero 1 0 (by dsimp only [sign]; decide +kernel),
      zero 1 2 (by dsimp only [sign]; decide +kernel),
      zero 1 3 (by dsimp only [sign]; decide +kernel),
      zero 1 4 (by dsimp only [sign]; decide +kernel),
      zero 2 1 (by dsimp only [sign]; decide +kernel),
      zero 2 3 (by dsimp only [sign]; decide +kernel),
      zero 3 0 (by dsimp only [sign]; decide +kernel),
      zero 3 2 (by dsimp only [sign]; decide +kernel),
      zero 4 0 (by dsimp only [sign]; decide +kernel),
      zero 4 1 (by dsimp only [sign]; decide +kernel),
      zero 4 2 (by dsimp only [sign]; decide +kernel),
      zero 4 5 (by dsimp only [sign]; decide +kernel),
      zero 5 0 (by dsimp only [sign]; decide +kernel)⟩
  · exact ⟨loss 0 2 (by dsimp only [sign]; decide +kernel),
      gain 0 3 (by dsimp only [sign]; decide +kernel),
      gain 0 4 (by dsimp only [sign]; decide +kernel),
      loss 0 5 (by dsimp only [sign]; decide +kernel),
      gain 1 5 (by dsimp only [sign]; decide +kernel),
      gain 2 0 (by dsimp only [sign]; decide +kernel),
      gain 2 4 (by dsimp only [sign]; decide +kernel),
      loss 2 5 (by dsimp only [sign]; decide +kernel),
      loss 3 1 (by dsimp only [sign]; decide +kernel),
      loss 3 4 (by dsimp only [sign]; decide +kernel),
      loss 3 5 (by dsimp only [sign]; decide +kernel),
      gain 4 3 (by dsimp only [sign]; decide +kernel),
      loss 5 1 (by dsimp only [sign]; decide +kernel),
      gain 5 2 (by dsimp only [sign]; decide +kernel),
      gain 5 3 (by dsimp only [sign]; decide +kernel),
      gain 5 4 (by dsimp only [sign]; decide +kernel)⟩

private def linear (C : Interaction) (x : State) (i : Species) : ℝ :=
  C i 0 * x 0 + (C i 1 * x 1 + (C i 2 * x 2 + (C i 3 * x 3 + (C i 4 * x 4 + C i 5 * x 5))))

private theorem rows {C : Interaction} (s : Sparse C) (x : State) (i : Species) :
    linear C (fun j => 1 - x j) i = row (gains C) x i := by
  have split : ∀ j : Species, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide +kernel
  rcases split i with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [r0,linear,s.diag,s.z01]
    dsimp only [z0,gains]
    ring
  · rw [r1,linear,s.diag,s.z10,s.z12,s.z13,s.z14]
    dsimp only [z1,gains]
    ring
  · rw [r2,linear,s.diag,s.z21,s.z23]
    dsimp only [z2,gains]
    ring
  · rw [r3,linear,s.diag,s.z30,s.z32]
    dsimp only [z3,gains]
    ring
  · rw [r4,linear,s.diag,s.z40,s.z41,s.z42,s.z45]
    dsimp only [z4,gains]
    ring
  · rw [r5,linear,s.diag,s.z50]
    dsimp only [z5,gains]
    ring

private def residual (B : Interaction) (r q : State) (S : Face) (j : Species) :=
  (q - formalFace B r S) j / q j

private theorem expanded {B : Interaction} {q r : State}
    (hq : ∀ i, 0 < q i) (eq : ∀ i, perCapita B r q i = 0)
    (S : Face) (i : Species) :
    rate B r S (label i) / speed B q (label i) =
      linear (M B q) (fun j => residual B r q S (label j)) i := by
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
  rw [same,← Equiv.sum_comp perm
    (fun j => scaled B q (label i) j * residual B r q S j)]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl

private theorem list_sum (w : Face → ℝ) (nn : ∀ S, 0 ≤ w S)
    (support : ∀ S, 0 < w S → S ∈ group) (f : Face → ℝ) :
    ∑ S, w S*f S =
      w (slot 24) * f (slot 24) +
      w (slot 25) * f (slot 25) +
      w (slot 28) * f (slot 28) +
      w (slot 29) * f (slot 29) +
      w (slot 56) * f (slot 56) +
      w (slot 57) * f (slot 57) +
      w (slot 60) * f (slot 60) +
      w (slot 37) * f (slot 37) +
      w (slot 38) * f (slot 38) +
      w (slot 42) * f (slot 42) +
      w (slot 43) * f (slot 43) := by
  have h : ∑ S ∈ group, w S*f S = ∑ S, w S*f S := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro S _ hS
    rw [le_antisymm (not_lt.mp fun hp => hS (support S hp)) (nn S), zero_mul]
  rw [← h, group,
    Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel),
    Finset.sum_singleton]
  simp only [add_assoc]

structure Witness (g : Gains) (w : ℕ → ℝ) (x : ℕ → State) : Prop where
  good : Good g
  nn : ∀ m, 0 ≤ w m
  mass : w 24 + w 25 + w 28 + w 29 + w 56 + w 57 + w 60 + w 37 + w 38 + w 42 + w 43 = 1
  present : ∀ m i, 0 < w m → label i ∈ slot m → 0 < x m i
  f24 : x 24 0 = 0 ∧ x 24 1 = 0 ∧ x 24 2 = 0 ∧ z3 g (x 24) = 0 ∧ z4 g (x 24) = 0 ∧ x 24 5 = 0
  f25 : z0 g (x 25) = 0 ∧ x 25 1 = 0 ∧ x 25 2 = 0 ∧ z3 g (x 25) = 0 ∧ z4 g (x 25) = 0 ∧ x 25 5 = 0
  f28 : x 28 0 = 0 ∧ x 28 1 = 0 ∧ z2 g (x 28) = 0 ∧ z3 g (x 28) = 0 ∧ z4 g (x 28) = 0 ∧ x 28 5 = 0
  f29 : z0 g (x 29) = 0 ∧ x 29 1 = 0 ∧ z2 g (x 29) = 0 ∧ z3 g (x 29) = 0 ∧ z4 g (x 29) = 0 ∧ x 29 5 = 0
  f56 : x 56 0 = 0 ∧ x 56 1 = 0 ∧ x 56 2 = 0 ∧ z3 g (x 56) = 0 ∧ z4 g (x 56) = 0 ∧ z5 g (x 56) = 0
  f57 : z0 g (x 57) = 0 ∧ x 57 1 = 0 ∧ x 57 2 = 0 ∧ z3 g (x 57) = 0 ∧ z4 g (x 57) = 0 ∧ z5 g (x 57) = 0
  f60 : x 60 0 = 0 ∧ x 60 1 = 0 ∧ z2 g (x 60) = 0 ∧ z3 g (x 60) = 0 ∧ z4 g (x 60) = 0 ∧ z5 g (x 60) = 0
  f37 : z0 g (x 37) = 0 ∧ x 37 1 = 0 ∧ z2 g (x 37) = 0 ∧ x 37 3 = 0 ∧ x 37 4 = 0 ∧ z5 g (x 37) = 0
  f38 : x 38 0 = 0 ∧ z1 g (x 38) = 0 ∧ z2 g (x 38) = 0 ∧ x 38 3 = 0 ∧ x 38 4 = 0 ∧ z5 g (x 38) = 0
  f42 : x 42 0 = 0 ∧ z1 g (x 42) = 0 ∧ x 42 2 = 0 ∧ z3 g (x 42) = 0 ∧ x 42 4 = 0 ∧ z5 g (x 42) = 0
  f43 : z0 g (x 43) = 0 ∧ z1 g (x 43) = 0 ∧ x 43 2 = 0 ∧ z3 g (x 43) = 0 ∧ x 43 4 = 0 ∧ z5 g (x 43) = 0
  mean : ∀ i, w 24 * row g (x 24) i +
      w 25 * row g (x 25) i +
      w 28 * row g (x 28) i +
      w 29 * row g (x 29) i +
      w 56 * row g (x 56) i +
      w 57 * row g (x 57) i +
      w 60 * row g (x 60) i +
      w 37 * row g (x 37) i +
      w 38 * row g (x 38) i +
      w 42 * row g (x 42) i +
      w 43 * row g (x 43) i ≤ 0

theorem normalized {B : Interaction} {q r : State}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (hq : ∀ i, 0 < q i) (eq : ∀ i, perCapita B r q i = 0)
    (w : Face → ℝ) (nn : ∀ S, 0 ≤ w S) (total : ∑ S, w S = 1)
    (physical : ∀ S, 0 < w S → feasible B r S)
    (support : ∀ S, 0 < w S → S ∈ group)
    (mean : ∀ i, (∑ S, w S * rate B r S i) ≤ 0) :
    ∃ g v x, Witness g v x := by
  obtain ⟨s,good⟩ := extract diag fit hq
  let g := gains (M B q)
  let v (m : ℕ) := w (slot m)
  let x (m : ℕ) (j : Species) := formalFace B r (slot m) (label j) / q (label j)
  have same (m : ℕ) : (fun j => 1 - x m j) = fun j => residual B r q (slot m) (label j) := by
    funext j
    dsimp only [x,residual]
    rw [Pi.sub_apply,sub_div,div_self (hq _).ne']
  have scale (m : ℕ) (i : Species) : row g (x m) i =
      rate B r (slot m) (label i) / speed B q (label i) := by
    have h := rows s (x m) i
    rw [same] at h
    exact h.symm.trans (expanded hq eq (slot m) i).symm
  have absent (m : ℕ) (i : Species) (hi : label i ∉ slot m) : x m i = 0 := by
    dsimp only [x]
    rw [formalFace_absent B r _ _ hi,zero_div]
  have resident (m : ℕ) (i : Species) (hi : label i ∈ slot m) : row g (x m) i = 0 := by
    have h : rate B r (slot m) (label i) = 0 :=
      formalRate_resident_of_principal B r principal _ _ hi
    rw [scale,h,zero_div]
  refine ⟨g,v,x,good,fun m => nn _,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have h := list_sum w nn support (fun _ => 1)
    simp only [mul_one,total] at h
    exact h.symm
  · intro m i hit hi
    exact div_pos (physical (slot m) hit (label i) hi) (hq (label i))
  · exact ⟨absent 24 0 (by decide +kernel),
      absent 24 1 (by decide +kernel),
      absent 24 2 (by decide +kernel),
      resident 24 3 (by decide +kernel),
      resident 24 4 (by decide +kernel),
      absent 24 5 (by decide +kernel)⟩
  · exact ⟨resident 25 0 (by decide +kernel),
      absent 25 1 (by decide +kernel),
      absent 25 2 (by decide +kernel),
      resident 25 3 (by decide +kernel),
      resident 25 4 (by decide +kernel),
      absent 25 5 (by decide +kernel)⟩
  · exact ⟨absent 28 0 (by decide +kernel),
      absent 28 1 (by decide +kernel),
      resident 28 2 (by decide +kernel),
      resident 28 3 (by decide +kernel),
      resident 28 4 (by decide +kernel),
      absent 28 5 (by decide +kernel)⟩
  · exact ⟨resident 29 0 (by decide +kernel),
      absent 29 1 (by decide +kernel),
      resident 29 2 (by decide +kernel),
      resident 29 3 (by decide +kernel),
      resident 29 4 (by decide +kernel),
      absent 29 5 (by decide +kernel)⟩
  · exact ⟨absent 56 0 (by decide +kernel),
      absent 56 1 (by decide +kernel),
      absent 56 2 (by decide +kernel),
      resident 56 3 (by decide +kernel),
      resident 56 4 (by decide +kernel),
      resident 56 5 (by decide +kernel)⟩
  · exact ⟨resident 57 0 (by decide +kernel),
      absent 57 1 (by decide +kernel),
      absent 57 2 (by decide +kernel),
      resident 57 3 (by decide +kernel),
      resident 57 4 (by decide +kernel),
      resident 57 5 (by decide +kernel)⟩
  · exact ⟨absent 60 0 (by decide +kernel),
      absent 60 1 (by decide +kernel),
      resident 60 2 (by decide +kernel),
      resident 60 3 (by decide +kernel),
      resident 60 4 (by decide +kernel),
      resident 60 5 (by decide +kernel)⟩
  · exact ⟨resident 37 0 (by decide +kernel),
      absent 37 1 (by decide +kernel),
      resident 37 2 (by decide +kernel),
      absent 37 3 (by decide +kernel),
      absent 37 4 (by decide +kernel),
      resident 37 5 (by decide +kernel)⟩
  · exact ⟨absent 38 0 (by decide +kernel),
      resident 38 1 (by decide +kernel),
      resident 38 2 (by decide +kernel),
      absent 38 3 (by decide +kernel),
      absent 38 4 (by decide +kernel),
      resident 38 5 (by decide +kernel)⟩
  · exact ⟨absent 42 0 (by decide +kernel),
      resident 42 1 (by decide +kernel),
      absent 42 2 (by decide +kernel),
      resident 42 3 (by decide +kernel),
      absent 42 4 (by decide +kernel),
      resident 42 5 (by decide +kernel)⟩
  · exact ⟨resident 43 0 (by decide +kernel),
      resident 43 1 (by decide +kernel),
      absent 43 2 (by decide +kernel),
      resident 43 3 (by decide +kernel),
      absent 43 4 (by decide +kernel),
      resident 43 5 (by decide +kernel)⟩
  · intro i
    have hp : 0 < speed B q (label i) :=
      mul_pos (neg_pos.mpr (diag (label i))) (hq (label i))
    have h := div_nonpos_of_nonpos_of_nonneg (mean (label i)) hp.le
    rw [list_sum w nn support (fun S => rate B r S (label i))] at h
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
end Maths.SixSpeciesClassification.Hybrid.PortfolioEleven1896Resident
