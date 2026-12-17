import Maths.SixSpeciesClassification.ProfileARowCertificates
import Maths.SixSpeciesClassification.Hybrid.Prefix
import Maths.SixSpeciesClassification.Hybrid.DualEightFaces

/-! Equilibrium and diagonal normalization for the three eight-mask hosts.
Every off-diagonal entry can vanish. The coefficients and their only joint restriction
follow directly from the two bit masks in each key. -/
namespace Maths.SixSpeciesClassification.Hybrid.PortfolioDualResident

open Maths.Counterexample
open ProfileAFormalFaces (formalFace formalRate)
open ProfileARowCertificates (maskFace)

noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
set_option Elab.async false

inductive Point | p2021 | p1441 | p1909 deriving DecidableEq

def key : Point → ℕ × ℕ
  | .p2021 => (0x765962904,0x365000100)
  | .p1441 => (0x6e5c70850,0x4c1c50000)
  | .p1909 => (0x7ab8e2208,0x3aa080008)

/-- The canonical signs and optional edge convention in local form.
The final interface identifies both with the shared definitions by reflexivity. -/
def signAt (arcs neg : Nat) (i j : Species) : ProfileACanonical.ArcSign :=
  if i = j ∨ neg.testBit (6*j.val+i.val) then 2
  else if arcs.testBit (6*j.val+i.val) then 1 else 0

def Fits (k : ℕ × ℕ) (B : Interaction) : Prop :=
  ∀ i j, B i j = 0 ∨ ProfileACanonical.RealizesSign (signAt k.1 k.2 i j) (B i j)

def label : Point → Species → Species
  | .p2021 => ![0,1,2,4,3,5]
  | .p1441 => ![0,2,4,3,1,5]
  | .p1909 => ![1,0,3,4,2,5]

private def inverse : Point → Species → Species
  | .p2021 => ![0,1,2,4,3,5]
  | .p1441 => ![0,4,1,3,2,5]
  | .p1909 => ![1,0,4,2,3,5]

def perm (pt : Point) : Equiv.Perm Species :=
  ⟨label pt, inverse pt,
    show ∀ i, inverse pt (label pt i) = i from by cases pt <;> decide +kernel,
    show ∀ i, label pt (inverse pt i) = i from by cases pt <;> decide +kernel⟩

/-- Local masks transported to the host coordinates on the indicated list. -/
def slot (pt : Point) (m : ℕ) : Face :=
  maskFace (match pt, m with
    | .p2021, 6 => 6
    | .p2021, 22 => 14
    | .p2021, 38 => 38
    | .p2021, 37 => 37
    | .p2021, 44 => 52
    | .p2021, 48 => 40
    | .p2021, 49 => 41
    | .p2021, 52 => 44
    | .p1441, 6 => 20
    | .p1441, 22 => 22
    | .p1441, 38 => 52
    | .p1441, 37 => 49
    | .p1441, 44 => 56
    | .p1441, 48 => 34
    | .p1441, 49 => 35
    | .p1441, 52 => 50
    | .p1909, 6 => 9
    | .p1909, 22 => 13
    | .p1909, 38 => 41
    | .p1909, 37 => 42
    | .p1909, 44 => 56
    | .p1909, 48 => 36
    | .p1909, 49 => 38
    | .p1909, 52 => 44
    | _, _ => 0)

def group (pt : Point) : Finset Face :=
  {slot pt 6, slot pt 22, slot pt 38, slot pt 37, slot pt 44, slot pt 48,
   slot pt 49, slot pt 52}

def speed (B : Interaction) (q : State) (i : Species) := -B i i * q i

private def scaled (B : Interaction) (q : State) (i j : Species) :=
  (-B i j * q j) / speed B q i

private def M (pt : Point) (B : Interaction) (q : State) (i j : Species) :=
  scaled B q (label pt i) (label pt j)

private structure Shape (C : Interaction) : Prop where
  diag : ∀ i, C i i = 1
  z01 : C 0 1 = 0
  z10 : C 1 0 = 0
  z14 : C 1 4 = 0
  z15 : C 1 5 = 0
  z30 : C 3 0 = 0
  z31 : C 3 1 = 0
  z32 : C 3 2 = 0
  z34 : C 3 4 = 0
  z40 : C 4 0 = 0
  z41 : C 4 1 = 0
  z42 : C 4 2 = 0
  z43 : C 4 3 = 0
  z50 : C 5 0 = 0
  hu : 0 ≤ C 0 2
  hd : 0 ≤ C 0 3
  hR : 0 ≤ -C 0 4
  he : 0 ≤ C 0 5
  hf : 0 ≤ -C 1 2
  hr : 0 ≤ -C 1 3
  ha : 0 ≤ -C 2 0
  hb : 0 ≤ C 2 1
  hi : 0 ≤ C 2 3
  hL : 0 ≤ -C 2 4
  hk : 0 ≤ C 2 5
  hl : 0 ≤ -C 3 5
  hm : 0 ≤ C 4 5
  hh : 0 ≤ -C 5 1
  hn : 0 ≤ -C 5 2
  hs : 0 ≤ C 5 3
  hp : 0 ≤ -C 5 4
  switch_hr : -C 5 1 = 0 ∨ -C 1 3 = 0

private theorem extract (pt : Point) {B : Interaction} {q : State}
    (diag : ∀ i, B i i < 0) (fit : Fits (key pt) B) (hq : ∀ i, 0 < q i) :
    Shape (M pt B q) := by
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
    zero 1 0 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 1 4 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 1 5 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 3 0 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 3 1 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 3 2 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 3 4 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 4 0 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 4 1 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 4 2 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 4 3 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 5 0 (by dsimp only [sign]; cases pt <;> decide +kernel),
    loss 0 2 (by dsimp only [sign]; cases pt <;> decide +kernel),
    loss 0 3 (by dsimp only [sign]; cases pt <;> decide +kernel),
    gain 0 4 (by dsimp only [sign]; cases pt <;> decide +kernel),
    loss 0 5 (by dsimp only [sign]; cases pt <;> decide +kernel),
    gain 1 2 (by dsimp only [sign]; cases pt <;> decide +kernel),
    gain 1 3 (by dsimp only [sign]; cases pt <;> decide +kernel),
    gain 2 0 (by dsimp only [sign]; cases pt <;> decide +kernel),
    loss 2 1 (by dsimp only [sign]; cases pt <;> decide +kernel),
    loss 2 3 (by dsimp only [sign]; cases pt <;> decide +kernel),
    gain 2 4 (by dsimp only [sign]; cases pt <;> decide +kernel),
    loss 2 5 (by dsimp only [sign]; cases pt <;> decide +kernel),
    gain 3 5 (by dsimp only [sign]; cases pt <;> decide +kernel),
    loss 4 5 (by dsimp only [sign]; cases pt <;> decide +kernel),
    gain 5 1 (by dsimp only [sign]; cases pt <;> decide +kernel),
    gain 5 2 (by dsimp only [sign]; cases pt <;> decide +kernel),
    loss 5 3 (by dsimp only [sign]; cases pt <;> decide +kernel),
    gain 5 4 (by dsimp only [sign]; cases pt <;> decide +kernel),
    ?_⟩
  have hs : sign 5 1 = 0 ∨ sign 1 3 = 0 := by
    dsimp only [sign]; cases pt <;> decide +kernel
  exact hs.imp (negzero 5 1) (negzero 1 3)

private def params (C : Interaction) (s : Shape C) : DualEight.Params :=
  ⟨C 0 2, C 0 3, -C 0 4, C 0 5, -C 1 2, -C 1 3, -C 2 0, C 2 1, C 2 3, -C 2 4, C 2 5, -C 3 5, C 4 5, -C 5 1, -C 5 2, C 5 3, -C 5 4,
   s.hu, s.hd, s.hR, s.he, s.hf, s.hr, s.ha, s.hb, s.hi, s.hL, s.hk, s.hl, s.hm, s.hh, s.hn, s.hs, s.hp,
   s.switch_hr⟩

private def linear (C : Interaction) (x : State) (i : Species) : ℝ :=
  C i 0 * x 0 + (C i 1 * x 1 + (C i 2 * x 2 + (C i 3 * x 3 + (C i 4 * x 4 + C i 5 * x 5))))

private theorem rows {C : Interaction} (s : Shape C) (x : State) (i : Species) :
    linear C x i = DualEight.Params.growth (params C s) x i := by
  have split : ∀ j : Species, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide +kernel
  rcases split i with rfl | rfl | rfl | rfl | rfl | rfl
  · change _ = DualEight.Params.g0 (params C s) x
    rw [linear,s.diag,s.z01,DualEight.Params.g0]
    dsimp only [params]
    ring
  · change _ = DualEight.Params.g1 (params C s) x
    rw [linear,s.diag,s.z10,s.z14,s.z15,DualEight.Params.g1]
    dsimp only [params]
    ring
  · change _ = DualEight.Params.g2 (params C s) x
    rw [linear,s.diag,DualEight.Params.g2]
    dsimp only [params]
    ring
  · change _ = DualEight.Params.g3 (params C s) x
    rw [linear,s.diag,s.z30,s.z31,s.z32,s.z34,DualEight.Params.g3]
    dsimp only [params]
    ring
  · change _ = DualEight.Params.g4 (params C s) x
    rw [linear,s.diag,s.z40,s.z41,s.z42,s.z43,DualEight.Params.g4]
    dsimp only [params]
    ring
  · change _ = DualEight.Params.g5 (params C s) x
    rw [linear,s.diag,s.z50,DualEight.Params.g5]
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

theorem model (pt : Point) {B : Interaction} {q r : State}
    (diag : ∀ i, B i i < 0) (fit : Fits (key pt) B)
    (hq : ∀ i, 0 < q i) (eq : ∀ i, perCapita B r q i = 0) :
    ∃ p : DualEight.Params, ∀ (S : Face) (i : Species),
      DualEight.Params.growth p (fun j => 1 - population pt B r q S j) i =
        formalRate B r S (label pt i) / speed B q (label pt i) := by
  have s := extract pt diag fit hq
  refine ⟨params _ s,?_⟩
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
end Maths.SixSpeciesClassification.Hybrid.PortfolioDualResident
