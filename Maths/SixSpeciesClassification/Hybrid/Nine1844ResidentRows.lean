import Maths.SixSpeciesClassification.Hybrid.WallOptional

/-! Coordinates and normalized resident equations at point 1844.
The same positive row divisor is used on every face. All sixteen retained
off-diagonal entries can independently vanish. Formal resident equations
hold even at zero weight. Population signs are used only at occupied faces. -/
namespace Maths.SixSpeciesClassification.Hybrid.PortfolioNine1844Resident
open Maths.Counterexample
open ProfileAFormalFaces (formalFace formalFace_absent formalRate_resident_of_principal)
open ProfileARowCertificates (maskFace)

noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def key : ℕ × ℕ := (0x3ee8f2220,0x648e0000)

def label : Species → Species := ![3,1,0,5,2,4]
private def back : Species → Species := ![2,1,4,0,5,3]

private def perm : Equiv.Perm Species :=
  ⟨label, back,
    show ∀ i, back (label i) = i from by decide +kernel,
    show ∀ i, label (back i) = i from by decide +kernel⟩

def slot (m : ℕ) : Face :=
  maskFace (match m with
    | 3 => 10
    | 7 => 11
    | 11 => 42
    | 13 => 41
    | 28 => 37
    | 30 => 39
    | 56 => 52
    | 58 => 54
    | 57 => 60
    | _ => 0)

def group : Finset Face :=
  {slot 3, slot 7, slot 11, slot 13, slot 28, slot 30, slot 56, slot 58, slot 57}

structure Gains where
  a : ℝ
  b : ℝ
  ell : ℝ
  c : ℝ
  p : ℝ
  q : ℝ
  t : ℝ
  d : ℝ
  f : ℝ
  g : ℝ
  h : ℝ
  i : ℝ
  m : ℝ
  j : ℝ
  k : ℝ
  l : ℝ

structure Good (cfs : Gains) : Prop where
  a : 0 ≤ cfs.a
  b : 0 ≤ cfs.b
  ell : 0 ≤ cfs.ell
  c : 0 ≤ cfs.c
  p : 0 ≤ cfs.p
  q : 0 ≤ cfs.q
  t : 0 ≤ cfs.t
  d : 0 ≤ cfs.d
  f : 0 ≤ cfs.f
  g : 0 ≤ cfs.g
  h : 0 ≤ cfs.h
  i : 0 ≤ cfs.i
  m : 0 ≤ cfs.m
  j : 0 ≤ cfs.j
  k : 0 ≤ cfs.k
  l : 0 ≤ cfs.l

def z0 (g : Gains) (x : State) : ℝ :=
  1 - x 0 + g.a * (x 1 - 1) + g.b * (x 3 - 1) + g.ell * (x 5 - 1)

def z1 (g : Gains) (x : State) : ℝ :=
  1 - x 1 - g.c * (x 0 - 1) + g.p * (x 3 - 1) + g.q * (x 4 - 1) + g.t * (x 5 - 1)

def z2 (g : Gains) (x : State) : ℝ :=
  1 - x 2 - g.d * (x 0 - 1) - g.f * (x 3 - 1)

def z3 (g : Gains) (x : State) : ℝ :=
  1 - x 3 - g.g * (x 0 - 1) + g.h * (x 2 - 1) - g.i * (x 4 - 1) - g.m * (x 5 - 1)

def z4 (g : Gains) (x : State) : ℝ :=
  1 - x 4 + g.j * (x 3 - 1) - g.k * (x 5 - 1)

def z5 (g : Gains) (x : State) : ℝ :=
  1 - x 5 + g.l * (x 4 - 1)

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
  ⟨-C 0 1,-C 0 3,-C 0 5,C 1 0,-C 1 3,-C 1 4,-C 1 5,C 2 0,C 2 3,C 3 0,-C 3 2,C 3 4,C 3 5,-C 4 3,C 4 5,-C 5 4⟩

private structure Sparse (C : Interaction) : Prop where
  diag : ∀ i, C i i = 1
  z02 : C 0 2 = 0
  z04 : C 0 4 = 0
  z12 : C 1 2 = 0
  z21 : C 2 1 = 0
  z24 : C 2 4 = 0
  z25 : C 2 5 = 0
  z31 : C 3 1 = 0
  z40 : C 4 0 = 0
  z41 : C 4 1 = 0
  z42 : C 4 2 = 0
  z50 : C 5 0 = 0
  z51 : C 5 1 = 0
  z52 : C 5 2 = 0
  z53 : C 5 3 = 0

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
      zero 0 2 (by dsimp only [sign]; decide +kernel),
      zero 0 4 (by dsimp only [sign]; decide +kernel),
      zero 1 2 (by dsimp only [sign]; decide +kernel),
      zero 2 1 (by dsimp only [sign]; decide +kernel),
      zero 2 4 (by dsimp only [sign]; decide +kernel),
      zero 2 5 (by dsimp only [sign]; decide +kernel),
      zero 3 1 (by dsimp only [sign]; decide +kernel),
      zero 4 0 (by dsimp only [sign]; decide +kernel),
      zero 4 1 (by dsimp only [sign]; decide +kernel),
      zero 4 2 (by dsimp only [sign]; decide +kernel),
      zero 5 0 (by dsimp only [sign]; decide +kernel),
      zero 5 1 (by dsimp only [sign]; decide +kernel),
      zero 5 2 (by dsimp only [sign]; decide +kernel),
      zero 5 3 (by dsimp only [sign]; decide +kernel)⟩
  · exact ⟨gain 0 1 (by dsimp only [sign]; decide +kernel),
      gain 0 3 (by dsimp only [sign]; decide +kernel),
      gain 0 5 (by dsimp only [sign]; decide +kernel),
      loss 1 0 (by dsimp only [sign]; decide +kernel),
      gain 1 3 (by dsimp only [sign]; decide +kernel),
      gain 1 4 (by dsimp only [sign]; decide +kernel),
      gain 1 5 (by dsimp only [sign]; decide +kernel),
      loss 2 0 (by dsimp only [sign]; decide +kernel),
      loss 2 3 (by dsimp only [sign]; decide +kernel),
      loss 3 0 (by dsimp only [sign]; decide +kernel),
      gain 3 2 (by dsimp only [sign]; decide +kernel),
      loss 3 4 (by dsimp only [sign]; decide +kernel),
      loss 3 5 (by dsimp only [sign]; decide +kernel),
      gain 4 3 (by dsimp only [sign]; decide +kernel),
      loss 4 5 (by dsimp only [sign]; decide +kernel),
      gain 5 4 (by dsimp only [sign]; decide +kernel)⟩

private def linear (C : Interaction) (x : State) (i : Species) : ℝ :=
  C i 0 * x 0 + (C i 1 * x 1 + (C i 2 * x 2 + (C i 3 * x 3 + (C i 4 * x 4 + C i 5 * x 5))))

private theorem rows {C : Interaction} (s : Sparse C) (x : State) (i : Species) :
    linear C (fun j => 1 - x j) i = row (gains C) x i := by
  have split : ∀ j : Species, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide +kernel
  rcases split i with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [r0,linear,s.diag,s.z02,s.z04]
    dsimp only [z0,gains]
    ring
  · rw [r1,linear,s.diag,s.z12]
    dsimp only [z1,gains]
    ring
  · rw [r2,linear,s.diag,s.z21,s.z24,s.z25]
    dsimp only [z2,gains]
    ring
  · rw [r3,linear,s.diag,s.z31]
    dsimp only [z3,gains]
    ring
  · rw [r4,linear,s.diag,s.z40,s.z41,s.z42]
    dsimp only [z4,gains]
    ring
  · rw [r5,linear,s.diag,s.z50,s.z51,s.z52,s.z53]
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
      w (slot 3) * f (slot 3) +
      w (slot 7) * f (slot 7) +
      w (slot 11) * f (slot 11) +
      w (slot 13) * f (slot 13) +
      w (slot 28) * f (slot 28) +
      w (slot 30) * f (slot 30) +
      w (slot 56) * f (slot 56) +
      w (slot 58) * f (slot 58) +
      w (slot 57) * f (slot 57) := by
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
    Finset.sum_singleton]
  simp only [add_assoc]

structure Witness (g : Gains) (w : ℕ → ℝ) (x : ℕ → State) : Prop where
  good : Good g
  nn : ∀ m, 0 ≤ w m
  mass : w 3 + w 7 + w 11 + w 13 + w 28 + w 30 + w 56 + w 58 + w 57 = 1
  present : ∀ m i, 0 < w m → label i ∈ slot m → 0 < x m i
  f3 : z0 g (x 3) = 0 ∧ z1 g (x 3) = 0 ∧ x 3 2 = 0 ∧ x 3 3 = 0 ∧ x 3 4 = 0 ∧ x 3 5 = 0
  f7 : z0 g (x 7) = 0 ∧ z1 g (x 7) = 0 ∧ z2 g (x 7) = 0 ∧ x 7 3 = 0 ∧ x 7 4 = 0 ∧ x 7 5 = 0
  f11 : z0 g (x 11) = 0 ∧ z1 g (x 11) = 0 ∧ x 11 2 = 0 ∧ z3 g (x 11) = 0 ∧ x 11 4 = 0 ∧ x 11 5 = 0
  f13 : z0 g (x 13) = 0 ∧ x 13 1 = 0 ∧ z2 g (x 13) = 0 ∧ z3 g (x 13) = 0 ∧ x 13 4 = 0 ∧ x 13 5 = 0
  f28 : x 28 0 = 0 ∧ x 28 1 = 0 ∧ z2 g (x 28) = 0 ∧ z3 g (x 28) = 0 ∧ z4 g (x 28) = 0 ∧ x 28 5 = 0
  f30 : x 30 0 = 0 ∧ z1 g (x 30) = 0 ∧ z2 g (x 30) = 0 ∧ z3 g (x 30) = 0 ∧ z4 g (x 30) = 0 ∧ x 30 5 = 0
  f56 : x 56 0 = 0 ∧ x 56 1 = 0 ∧ x 56 2 = 0 ∧ z3 g (x 56) = 0 ∧ z4 g (x 56) = 0 ∧ z5 g (x 56) = 0
  f58 : x 58 0 = 0 ∧ z1 g (x 58) = 0 ∧ x 58 2 = 0 ∧ z3 g (x 58) = 0 ∧ z4 g (x 58) = 0 ∧ z5 g (x 58) = 0
  f57 : z0 g (x 57) = 0 ∧ x 57 1 = 0 ∧ x 57 2 = 0 ∧ z3 g (x 57) = 0 ∧ z4 g (x 57) = 0 ∧ z5 g (x 57) = 0
  mean : ∀ i, w 3 * row g (x 3) i +
      w 7 * row g (x 7) i +
      w 11 * row g (x 11) i +
      w 13 * row g (x 13) i +
      w 28 * row g (x 28) i +
      w 30 * row g (x 30) i +
      w 56 * row g (x 56) i +
      w 58 * row g (x 58) i +
      w 57 * row g (x 57) i ≤ 0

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
  refine ⟨g,v,x,good,fun m => nn _,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have h := list_sum w nn support (fun _ => 1)
    simp only [mul_one,total] at h
    exact h.symm
  · intro m i hit hi
    exact div_pos (physical (slot m) hit (label i) hi) (hq (label i))
  · exact ⟨resident 3 0 (by decide +kernel),
      resident 3 1 (by decide +kernel),
      absent 3 2 (by decide +kernel),
      absent 3 3 (by decide +kernel),
      absent 3 4 (by decide +kernel),
      absent 3 5 (by decide +kernel)⟩
  · exact ⟨resident 7 0 (by decide +kernel),
      resident 7 1 (by decide +kernel),
      resident 7 2 (by decide +kernel),
      absent 7 3 (by decide +kernel),
      absent 7 4 (by decide +kernel),
      absent 7 5 (by decide +kernel)⟩
  · exact ⟨resident 11 0 (by decide +kernel),
      resident 11 1 (by decide +kernel),
      absent 11 2 (by decide +kernel),
      resident 11 3 (by decide +kernel),
      absent 11 4 (by decide +kernel),
      absent 11 5 (by decide +kernel)⟩
  · exact ⟨resident 13 0 (by decide +kernel),
      absent 13 1 (by decide +kernel),
      resident 13 2 (by decide +kernel),
      resident 13 3 (by decide +kernel),
      absent 13 4 (by decide +kernel),
      absent 13 5 (by decide +kernel)⟩
  · exact ⟨absent 28 0 (by decide +kernel),
      absent 28 1 (by decide +kernel),
      resident 28 2 (by decide +kernel),
      resident 28 3 (by decide +kernel),
      resident 28 4 (by decide +kernel),
      absent 28 5 (by decide +kernel)⟩
  · exact ⟨absent 30 0 (by decide +kernel),
      resident 30 1 (by decide +kernel),
      resident 30 2 (by decide +kernel),
      resident 30 3 (by decide +kernel),
      resident 30 4 (by decide +kernel),
      absent 30 5 (by decide +kernel)⟩
  · exact ⟨absent 56 0 (by decide +kernel),
      absent 56 1 (by decide +kernel),
      absent 56 2 (by decide +kernel),
      resident 56 3 (by decide +kernel),
      resident 56 4 (by decide +kernel),
      resident 56 5 (by decide +kernel)⟩
  · exact ⟨absent 58 0 (by decide +kernel),
      resident 58 1 (by decide +kernel),
      absent 58 2 (by decide +kernel),
      resident 58 3 (by decide +kernel),
      resident 58 4 (by decide +kernel),
      resident 58 5 (by decide +kernel)⟩
  · exact ⟨resident 57 0 (by decide +kernel),
      absent 57 1 (by decide +kernel),
      absent 57 2 (by decide +kernel),
      resident 57 3 (by decide +kernel),
      resident 57 4 (by decide +kernel),
      resident 57 5 (by decide +kernel)⟩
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
end Maths.SixSpeciesClassification.Hybrid.PortfolioNine1844Resident
