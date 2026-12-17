import Maths.SixSpeciesClassification.ProfileARowCertificates
import Maths.SixSpeciesClassification.Hybrid.Prefix
import Maths.SixSpeciesClassification.Hybrid.FilteredPool
import Maths.SixSpeciesClassification.Hybrid.FilteredSigns

/-! Equilibrium and diagonal normalization for the two seven-mask hosts.
Every off-diagonal entry can vanish. The local coefficient restrictions
follow directly from the two bit masks in each key. -/
namespace Maths.SixSpeciesClassification.Hybrid.PortfolioFilteredResident

open Maths.Counterexample
open ProfileAFormalFaces (formalFace formalRate)
open ProfileARowCertificates (maskFace)

noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
set_option Elab.async false

inductive Point | p1706 | p1723 deriving DecidableEq

def key : Point → ℕ × ℕ
  | .p1706 => (0x5cac11a04,0x480411000)
  | .p1723 => (0x58ac11a14,0x580400004)

/-- The canonical signs and optional edge convention in local form.
The final interface identifies both with the shared definitions by reflexivity. -/
def signAt (arcs neg : Nat) (i j : Species) : ProfileACanonical.ArcSign :=
  if i = j ∨ neg.testBit (6*j.val+i.val) then 2
  else if arcs.testBit (6*j.val+i.val) then 1 else 0

def Fits (k : ℕ × ℕ) (B : Interaction) : Prop :=
  ∀ i j, B i j = 0 ∨ ProfileACanonical.RealizesSign (signAt k.1 k.2 i j) (B i j)

def label (_ : Point) : Species → Species := id

def perm (_ : Point) : Equiv.Perm Species := Equiv.refl _

def masks : Point → List ℕ
  | .p1706 => FilteredSigns.masks1706
  | .p1723 => FilteredSigns.masks1723

def group : Point → Finset Face
  | .p1706 => {maskFace 15, maskFace 39, maskFace 54, maskFace 60, maskFace 29, maskFace 56, maskFace 57}
  | .p1723 => {maskFace 29, maskFace 15, maskFace 39, maskFace 54, maskFace 60, maskFace 50, maskFace 58}

private def branch : Point → Interaction → Prop
  | .p1706, C => 0 ≤ C 0 2 ∧ 0 ≤ -C 0 5 ∧ 0 ≤ -C 2 0 ∧ 0 ≤ -C 2 5 ∧ 0 ≤ C 4 2 ∧ -C 4 0 = 0
  | .p1723, C => C 0 2 ≤ 0 ∧ -C 0 5 = 0 ∧ -C 2 0 ≤ 0 ∧ -C 2 5 ≤ 0 ∧ C 4 2 ≤ 0 ∧ 0 ≤ -C 4 0

def host : Point → FilteredPentagon.System → Prop
  | .p1706 => FilteredPentagon.System.Host1706
  | .p1723 => FilteredPentagon.System.Host1723

def speed (B : Interaction) (q : State) (i : Species) := -B i i * q i

private def scaled (B : Interaction) (q : State) (i j : Species) :=
  (-B i j * q j) / speed B q i

private def M (pt : Point) (B : Interaction) (q : State) (i j : Species) :=
  scaled B q (label pt i) (label pt j)

private structure Shape (pt : Point) (C : Interaction) : Prop where
  diag : ∀ i, C i i = 1
  z01 : C 0 1 = 0
  z03 : C 0 3 = 0
  z04 : C 0 4 = 0
  z10 : C 1 0 = 0
  z12 : C 1 2 = 0
  z13 : C 1 3 = 0
  z21 : C 2 1 = 0
  z23 : C 2 3 = 0
  z24 : C 2 4 = 0
  z30 : C 3 0 = 0
  z32 : C 3 2 = 0
  z35 : C 3 5 = 0
  z41 : C 4 1 = 0
  z50 : C 5 0 = 0
  z52 : C 5 2 = 0
  z54 : C 5 4 = 0
  hf : 0 ≤ -C 1 4
  hg : 0 ≤ C 1 5
  hu : 0 ≤ -C 3 1
  hv : 0 ≤ -C 3 4
  hb : 0 ≤ C 4 3
  hc : 0 ≤ C 4 5
  hr : 0 ≤ -C 5 1
  hs : 0 ≤ -C 5 3
  select : branch pt C

private theorem extract (pt : Point) {B : Interaction} {q : State}
    (diag : ∀ i, B i i < 0) (fit : Fits (key pt) B) (hq : ∀ i, 0 < q i) :
    Shape pt (M pt B q) := by
  have pos (i : Species) : 0 < speed B q i := mul_pos (neg_pos.mpr (diag i)) (hq i)
  let sign (i j : Species) := signAt (key pt).1 (key pt).2 (label pt i) (label pt j)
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
  refine ⟨fun i => div_self (pos (label pt i)).ne',
    zero 0 1 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 0 3 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 0 4 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 1 0 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 1 2 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 1 3 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 2 1 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 2 3 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 2 4 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 3 0 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 3 2 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 3 5 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 4 1 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 5 0 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 5 2 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 5 4 (by dsimp only [sign]; cases pt <;> decide +kernel),
    gain 1 4 (by dsimp only [sign]; cases pt <;> decide +kernel),
    loss 1 5 (by dsimp only [sign]; cases pt <;> decide +kernel),
    gain 3 1 (by dsimp only [sign]; cases pt <;> decide +kernel),
    gain 3 4 (by dsimp only [sign]; cases pt <;> decide +kernel),
    loss 4 3 (by dsimp only [sign]; cases pt <;> decide +kernel),
    loss 4 5 (by dsimp only [sign]; cases pt <;> decide +kernel),
    gain 5 1 (by dsimp only [sign]; cases pt <;> decide +kernel),
    gain 5 3 (by dsimp only [sign]; cases pt <;> decide +kernel),
    ?_⟩
  dsimp only [sign] at loss gain negzero
  cases pt
  · exact ⟨loss 0 2 (by decide +kernel), gain 0 5 (by decide +kernel),
      gain 2 0 (by decide +kernel), gain 2 5 (by decide +kernel),
      loss 4 2 (by decide +kernel), negzero 4 0 (by decide +kernel)⟩
  · exact ⟨neg_nonneg.mp (gain 0 2 (by decide +kernel)), negzero 0 5 (by decide +kernel),
      neg_nonpos.mpr (loss 2 0 (by decide +kernel)), neg_nonpos.mpr (loss 2 5 (by decide +kernel)),
      neg_nonneg.mp (gain 4 2 (by decide +kernel)), gain 4 0 (by decide +kernel)⟩

private def params {pt : Point} (C : Interaction) (s : Shape pt C) : FilteredPentagon.System :=
  ⟨C 0 2, -C 0 5, -C 2 0, -C 2 5, C 4 2, -C 4 0, -C 1 4, C 1 5, -C 3 1, -C 3 4, C 4 3, C 4 5, -C 5 1, -C 5 3,
   s.hf, s.hg, s.hu, s.hv, s.hb, s.hc, s.hr, s.hs,
   by cases pt; exact Or.inl s.select; exact Or.inr s.select⟩

private theorem selected {pt : Point} (C : Interaction) (s : Shape pt C) :
    host pt (params C s) := by cases pt <;> exact s.select

private def linear (C : Interaction) (x : State) (i : Species) : ℝ :=
  C i 0 * x 0 + (C i 1 * x 1 + (C i 2 * x 2 + (C i 3 * x 3 + (C i 4 * x 4 + C i 5 * x 5))))

private theorem rows {pt : Point} {C : Interaction} (s : Shape pt C) (x : State) (i : Species) :
    linear C x i = FilteredPentagon.System.G (params C s) x i := by
  have split : ∀ j : Species, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide +kernel
  rcases split i with rfl | rfl | rfl | rfl | rfl | rfl
  · change _ = FilteredPentagon.System.G0 (params C s) x
    rw [linear,s.diag,s.z01,s.z03,s.z04,FilteredPentagon.System.G0]
    dsimp only [params]
    ring
  · change _ = FilteredPentagon.System.G1 (params C s) x
    rw [linear,s.diag,s.z10,s.z12,s.z13,FilteredPentagon.System.G1]
    dsimp only [params]
    ring
  · change _ = FilteredPentagon.System.G2 (params C s) x
    rw [linear,s.diag,s.z21,s.z23,s.z24,FilteredPentagon.System.G2]
    dsimp only [params]
    ring
  · change _ = FilteredPentagon.System.G3 (params C s) x
    rw [linear,s.diag,s.z30,s.z32,s.z35,FilteredPentagon.System.G3]
    dsimp only [params]
    ring
  · change _ = FilteredPentagon.System.G4 (params C s) x
    rw [linear,s.diag,s.z41,FilteredPentagon.System.G4]
    dsimp only [params]
    ring
  · change _ = FilteredPentagon.System.G5 (params C s) x
    rw [linear,s.diag,s.z50,s.z52,s.z54,FilteredPentagon.System.G5]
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
    (hq : ∀ i, 0 < q i) (s : Shape pt (M pt B q)) :
    ∀ d : State, (∃ j, d j ≠ 0) → ∃ i, 0 < d i * (params _ s).G d i := by
  intro d hd
  obtain ⟨j,hj⟩ := hd
  let z : State := fun k => q k * d k
  have nz : z ≠ 0 := fun h => mul_ne_zero (hq j).ne' hj (congrFun h j)
  obtain ⟨i,hi⟩ := PrincipalGrowth.sign_of_nonzero (-B) principal z nz
  have hp : 0 < speed B q i := mul_pos (neg_pos.mpr (diag i)) (hq i)
  have m : ((-B) *ᵥ z) i / speed B q i = linear (M pt B q) d i := by
    change (∑ k, -B i k * (q k * d k)) / speed B q i = _
    rw [Finset.sum_div]
    trans ∑ k, scaled B q i k * d k
    · apply Finset.sum_congr rfl
      intro k _
      rw [scaled,div_mul_eq_mul_div,mul_assoc]
    simp only [Fin.sum_univ_succ,
      Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    rfl
  refine ⟨i, ?_⟩
  rw [← rows s,← m,← mul_div_assoc]
  apply div_pos _ hp
  apply pos_of_mul_pos_right _ (hq i).le
  rw [← mul_assoc]
  exact hi

theorem model (pt : Point) {B : Interaction} {q r : State}
    (diag : ∀ i, B i i < 0) (fit : Fits (key pt) B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (hq : ∀ i, 0 < q i) (eq : ∀ i, perCapita B r q i = 0) :
    ∃ p : FilteredPentagon.System, host pt p ∧
      (∀ d : State, (∃ j, d j ≠ 0) → ∃ i, 0 < d i * p.G d i) ∧ ∀ (S : Face) (i : Species),
      p.G (fun j => 1 - population pt B r q S j) i =
        formalRate B r S (label pt i) / speed B q (label pt i) := by
  have s := extract pt diag fit hq
  refine ⟨params _ s,selected _ s,reversal pt diag principal hq s,?_⟩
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
end Maths.SixSpeciesClassification.Hybrid.PortfolioFilteredResident
