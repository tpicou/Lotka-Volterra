import Maths.SixSpeciesClassification.ProfileARowCertificates
import Maths.SixSpeciesClassification.Hybrid.Prefix
import Maths.SixSpeciesClassification.Hybrid.Opt1745Faces

/-! Equilibrium and diagonal normalization for the optional host at 1745.
Every off-diagonal entry can vanish. The signs of the normalized coefficients
follow directly from the two bit masks in each key. -/
namespace Maths.SixSpeciesClassification.Hybrid.Portfolio1745Resident

open Maths.Counterexample
open ProfileAFormalFaces (formalFace formalRate)
open ProfileARowCertificates (maskFace)

noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
set_option Elab.async false

inductive Point | p1745 deriving DecidableEq

def pointKey : Point → ℕ × ℕ
  | .p1745 => (0x1eacb0524,0x140400500)

/-- The canonical signs and optional edge convention in local form.
The final interface identifies both with the shared definitions by reflexivity. -/
def signAt (arcs neg : Nat) (i j : Species) : ProfileACanonical.ArcSign :=
  if i = j ∨ neg.testBit (6*j.val+i.val) then 2
  else if arcs.testBit (6*j.val+i.val) then 1 else 0

def Fits (k : ℕ × ℕ) (B : Interaction) : Prop :=
  ∀ i j, B i j = 0 ∨ ProfileACanonical.RealizesSign (signAt k.1 k.2 i j) (B i j)

def label (_ : Point) : Species → Species := ![0,1,2,3,4,5]

def perm (pt : Point) : Equiv.Perm Species :=
  ⟨label pt,label pt,
    show ∀ i, label pt (label pt i) = i from by cases pt; decide +kernel,
    show ∀ i, label pt (label pt i) = i from by cases pt; decide +kernel⟩

/-- Local masks transported to the host coordinates on the indicated list. -/
def slot (pt : Point) (m : ℕ) : Face :=
  maskFace (match pt, m with
    | .p1745, 22 => 22
    | .p1745, 23 => 23
    | .p1745, 28 => 28
    | .p1745, 29 => 29
    | .p1745, 35 => 35
    | .p1745, 38 => 38
    | .p1745, 56 => 56
    | .p1745, 58 => 58
    | _, _ => 0)

def pointGroup (pt : Point) : Finset Face :=
  {slot pt 22, slot pt 23, slot pt 28, slot pt 29, slot pt 35, slot pt 38, slot pt 56, slot pt 58}

def speed (B : Interaction) (q : State) (i : Species) := -B i i * q i

private def scaled (B : Interaction) (q : State) (i j : Species) :=
  (-B i j * q j) / speed B q i

private def M (pt : Point) (B : Interaction) (q : State) (i j : Species) :=
  scaled B q (label pt i) (label pt j)

private structure Shape (C : Interaction) : Prop where
  diag : ∀ i, C i i = 1
  z01 : C 0 1 = 0
  z02 : C 0 2 = 0
  z03 : C 0 3 = 0
  z04 : C 0 4 = 0
  z10 : C 1 0 = 0
  z12 : C 1 2 = 0
  z23 : C 2 3 = 0
  z24 : C 2 4 = 0
  z30 : C 3 0 = 0
  z31 : C 3 1 = 0
  z32 : C 3 2 = 0
  z35 : C 3 5 = 0
  z40 : C 4 0 = 0
  z45 : C 4 5 = 0
  z51 : C 5 1 = 0
  h05 : 0 ≤ C 0 5
  h13 : 0 ≤ -C 1 3
  h14 : 0 ≤ -C 1 4
  h15 : 0 ≤ -C 1 5
  h20 : 0 ≤ -C 2 0
  h21 : 0 ≤ C 2 1
  h25 : 0 ≤ C 2 5
  h34 : 0 ≤ -C 3 4
  h41 : 0 ≤ C 4 1
  h42 : 0 ≤ -C 4 2
  h43 : 0 ≤ C 4 3
  h50 : 0 ≤ -C 5 0
  h52 : 0 ≤ -C 5 2
  h53 : 0 ≤ -C 5 3
  h54 : 0 ≤ -C 5 4

private theorem extract (pt : Point) {B : Interaction} {q : State}
    (diag : ∀ i, B i i < 0) (fit : Fits (pointKey pt) B) (hq : ∀ i, 0 < q i) :
    Shape (M pt B q) := by
  have pos (i : Species) : 0 < speed B q i := mul_pos (neg_pos.mpr (diag i)) (hq i)
  let sign (i j : Species) := signAt (pointKey pt).1 (pointKey pt).2 (label pt i) (label pt j)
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
  refine ⟨fun i => div_self (pos (label pt i)).ne',
    zero 0 1 (by dsimp only [sign]; cases pt; decide +kernel),
    zero 0 2 (by dsimp only [sign]; cases pt; decide +kernel),
    zero 0 3 (by dsimp only [sign]; cases pt; decide +kernel),
    zero 0 4 (by dsimp only [sign]; cases pt; decide +kernel),
    zero 1 0 (by dsimp only [sign]; cases pt; decide +kernel),
    zero 1 2 (by dsimp only [sign]; cases pt; decide +kernel),
    zero 2 3 (by dsimp only [sign]; cases pt; decide +kernel),
    zero 2 4 (by dsimp only [sign]; cases pt; decide +kernel),
    zero 3 0 (by dsimp only [sign]; cases pt; decide +kernel),
    zero 3 1 (by dsimp only [sign]; cases pt; decide +kernel),
    zero 3 2 (by dsimp only [sign]; cases pt; decide +kernel),
    zero 3 5 (by dsimp only [sign]; cases pt; decide +kernel),
    zero 4 0 (by dsimp only [sign]; cases pt; decide +kernel),
    zero 4 5 (by dsimp only [sign]; cases pt; decide +kernel),
    zero 5 1 (by dsimp only [sign]; cases pt; decide +kernel),
    loss 0 5 (by dsimp only [sign]; cases pt; decide +kernel),
    gain 1 3 (by dsimp only [sign]; cases pt; decide +kernel),
    gain 1 4 (by dsimp only [sign]; cases pt; decide +kernel),
    gain 1 5 (by dsimp only [sign]; cases pt; decide +kernel),
    gain 2 0 (by dsimp only [sign]; cases pt; decide +kernel),
    loss 2 1 (by dsimp only [sign]; cases pt; decide +kernel),
    loss 2 5 (by dsimp only [sign]; cases pt; decide +kernel),
    gain 3 4 (by dsimp only [sign]; cases pt; decide +kernel),
    loss 4 1 (by dsimp only [sign]; cases pt; decide +kernel),
    gain 4 2 (by dsimp only [sign]; cases pt; decide +kernel),
    loss 4 3 (by dsimp only [sign]; cases pt; decide +kernel),
    gain 5 0 (by dsimp only [sign]; cases pt; decide +kernel),
    gain 5 2 (by dsimp only [sign]; cases pt; decide +kernel),
    gain 5 3 (by dsimp only [sign]; cases pt; decide +kernel),
    gain 5 4 (by dsimp only [sign]; cases pt; decide +kernel)⟩

private def params (C : Interaction) (s : Shape C) : Opt1745.Params :=
  ⟨C 0 5, -C 1 3, -C 1 4, -C 1 5, -C 2 0, C 2 1, C 2 5, -C 3 4, C 4 1, -C 4 2, C 4 3, -C 5 0, -C 5 2, -C 5 3, -C 5 4,
   s.h05, s.h13, s.h14, s.h15, s.h20, s.h21, s.h25, s.h34, s.h41, s.h42, s.h43, s.h50, s.h52, s.h53, s.h54⟩

private def linear (C : Interaction) (x : State) (i : Species) : ℝ :=
  C i 0 * x 0 + (C i 1 * x 1 + (C i 2 * x 2 + (C i 3 * x 3 + (C i 4 * x 4 + C i 5 * x 5))))

private theorem rows {C : Interaction} (s : Shape C) (x : State) (i : Species) :
    linear C x i = Opt1745.Params.G (params C s) x i := by
  have split : ∀ j : Species, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide +kernel
  rcases split i with rfl | rfl | rfl | rfl | rfl | rfl
  · change _ = Opt1745.Params.g0 (params C s) x
    rw [linear,s.diag,s.z01,s.z02,s.z03,s.z04,Opt1745.Params.g0]
    dsimp only [params]
    ring
  · change _ = Opt1745.Params.g1 (params C s) x
    rw [linear,s.diag,s.z10,s.z12,Opt1745.Params.g1]
    dsimp only [params]
    ring
  · change _ = Opt1745.Params.g2 (params C s) x
    rw [linear,s.diag,s.z23,s.z24,Opt1745.Params.g2]
    dsimp only [params]
    ring
  · change _ = Opt1745.Params.g3 (params C s) x
    rw [linear,s.diag,s.z30,s.z31,s.z32,s.z35,Opt1745.Params.g3]
    dsimp only [params]
    ring
  · change _ = Opt1745.Params.g4 (params C s) x
    rw [linear,s.diag,s.z40,s.z45,Opt1745.Params.g4]
    dsimp only [params]
    ring
  · change _ = Opt1745.Params.g5 (params C s) x
    rw [linear,s.diag,s.z51,Opt1745.Params.g5]
    dsimp only [params]
    ring

private def residual (B : Interaction) (r q : State) (S : Face) (j : Species) :=
  (q - formalFace B r S) j / q j

private theorem expanded (pt : Point) {B : Interaction} {q r : State}
    (hq : ∀ i, 0 < q i) (eq : ∀ i, perCapita B r q i = 0)
    (S : Face) (i : Species) :
    formalRate B r S (label pt i) / speed B q (label pt i) =
      linear (M pt B q) (fun j => residual B r q S (label pt j)) i := by
  have full (i : Species) : formalRate B r S i = ∑ j, -B i j * (q - formalFace B r S) j := by
    change r i + ∑ j, B i j * formalFace B r S j = _
    have h : r i + ∑ j, B i j * q j = 0 := eq i
    simp only [Pi.sub_apply,mul_sub,neg_mul,Finset.sum_sub_distrib,Finset.sum_neg_distrib]
    linarith only [h]
  have same (i : Species) : formalRate B r S i / speed B q i =
      ∑ j, scaled B q i j * residual B r q S j := by
    rw [full,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [scaled,residual,div_mul_eq_mul_div,mul_assoc,mul_comm (q j),div_mul_cancel₀ _ (hq j).ne']
  rw [same,← Equiv.sum_comp (perm pt)
    (fun j => scaled B q (label pt i) j * residual B r q S j)]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl

/-- The actual population on a formal face, relative to its positive
equilibrium coordinate. -/
def population (pt : Point) (B : Interaction) (r q : State) (S : Face) (i : Species) :=
  formalFace B r S (label pt i) / q (label pt i)

open Matrix in
private theorem reversal (pt : Point) {B : Interaction} {q : State}
    (diag : ∀ i, B i i < 0) (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (hq : ∀ i, 0 < q i) (s : Shape (M pt B q)) :
    ∀ d : State, (∃ j, d j ≠ 0) → ∃ i, 0 < d i * (params _ s).G d i := by
  intro d hd
  obtain ⟨j,hj⟩ := hd
  let σ := perm pt
  let z : State := fun k => q k * d (σ.symm k)
  have nz : z ≠ 0 := by
    intro hz
    have h := congrFun hz (σ j)
    change q (σ j) * d (σ.symm (σ j)) = 0 at h
    rw [σ.symm_apply_apply] at h
    exact mul_ne_zero (hq _).ne' hj h
  obtain ⟨k,hk⟩ := PrincipalGrowth.sign_of_nonzero (-B) principal z nz
  obtain ⟨i,rfl⟩ := σ.surjective k
  have hp : 0 < speed B q (σ i) := mul_pos (neg_pos.mpr (diag _)) (hq _)
  have m : ((-B) *ᵥ z) (σ i) / speed B q (σ i) = linear (M pt B q) d i := by
    change (∑ k, -B (σ i) k * (q k * d (σ.symm k))) / speed B q (σ i) = _
    rw [Finset.sum_div, ← Equiv.sum_comp σ
      (fun k => -B (σ i) k * (q k * d (σ.symm k)) / speed B q (σ i))]
    trans ∑ k, scaled B q (σ i) (σ k) * d k
    · apply Finset.sum_congr rfl
      intro k _
      rw [σ.symm_apply_apply,scaled,div_mul_eq_mul_div,mul_assoc]
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    rfl
  refine ⟨i, ?_⟩
  rw [← rows s,← m,← mul_div_assoc]
  apply div_pos _ hp
  apply pos_of_mul_pos_right _ (hq (σ i)).le
  rw [← mul_assoc]
  have zi : z (σ i) = q (σ i) * d i := by simp only [z, σ.symm_apply_apply]
  rw [← zi]
  exact hk

theorem model (pt : Point) {B : Interaction} {q r : State}
    (diag : ∀ i, B i i < 0) (fit : Fits (pointKey pt) B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (hq : ∀ i, 0 < q i) (eq : ∀ i, perCapita B r q i = 0) :
    ∃ p : Opt1745.Params, (∀ d : State, (∃ j, d j ≠ 0) → ∃ i, 0 < d i * p.G d i) ∧
      ∀ (S : Face) (i : Species),
      Opt1745.Params.G p (fun j => 1 - population pt B r q S j) i =
        formalRate B r S (label pt i) / speed B q (label pt i) := by
  have s := extract pt diag fit hq
  refine ⟨params _ s,reversal pt diag principal hq s,?_⟩
  intro S i
  have h : (fun j => residual B r q S (label pt j)) =
      (fun j => 1 - population pt B r q S j) := by
    funext j
    rw [residual,population,Pi.sub_apply,sub_div,div_self (hq _).ne']
  rw [expanded pt hq eq S i,h]
  exact (rows s (fun j => 1 - population pt B r q S j) i).symm

open Lean Elab Command in
run_cmd do
  for decl in #[``model] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Portfolio1745Resident
