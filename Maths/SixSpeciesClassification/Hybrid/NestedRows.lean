import Maths.SixSpeciesClassification.ProfileARowCertificates
import Maths.SixSpeciesClassification.Hybrid.Prefix
import Maths.SixSpeciesClassification.Hybrid.NestedTable

/-! The three nested hosts in common local coordinates.
Populations are divided by the positive equilibrium and growth by
the corresponding positive diagonal speed. The three switches follow
from the missing interactions even if other interactions vanish. -/
namespace Maths.SixSpeciesClassification.Hybrid.PortfolioNestedResident

open Maths.Counterexample
open ProfileAFormalFaces (formalFace formalRate)
open ProfileARowCertificates (maskFace)

noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
set_option Elab.async false

inductive Point | p1725 | p1711 | p626 deriving DecidableEq

def key : Point → ℕ × ℕ
  | .p1725 => (0x6e9518850,0x4c1418000)
  | .p1711 => (0x563d28460,0x63920000)
  | .p626 => (0x6eb928420,0x63828000)

/-- The canonical signs and optional edge convention in local form.
The final interface identifies both with the shared definitions by reflexivity. -/
def signAt (arcs neg : Nat) (i j : Species) : ProfileACanonical.ArcSign :=
  if i = j ∨ neg.testBit (6*j.val+i.val) then 2
  else if arcs.testBit (6*j.val+i.val) then 1 else 0

def Fits (k : ℕ × ℕ) (B : Interaction) : Prop :=
  ∀ i j, B i j = 0 ∨ ProfileACanonical.RealizesSign (signAt k.1 k.2 i j) (B i j)

def label : Point → Species → Species
  | .p1725 => ![0,1,2,3,4,5]
  | .p1711 => ![0,1,3,2,5,4]
  | .p626 => ![0,1,2,3,5,4]

def perm (pt : Point) : Equiv.Perm Species :=
  ⟨label pt, label pt,
    show ∀ i, label pt (label pt i) = i from by cases pt <;> decide +kernel,
    show ∀ i, label pt (label pt i) = i from by cases pt <;> decide +kernel⟩

/-- Local mask to original face on the nine listed masks. -/
def slot (pt : Point) (m : ℕ) : Face :=
  maskFace (match pt, m with
    | .p1725, 25 => 25
    | .p1725, 27 => 27
    | .p1725, 28 => 28
    | .p1725, 30 => 30
    | .p1725, 34 => 34
    | .p1725, 35 => 35
    | .p1725, 49 => 49
    | .p1725, 50 => 50
    | .p1725, 60 => 60
    | .p1711, 25 => 37
    | .p1711, 27 => 39
    | .p1711, 28 => 44
    | .p1711, 30 => 46
    | .p1711, 34 => 18
    | .p1711, 35 => 19
    | .p1711, 49 => 49
    | .p1711, 50 => 50
    | .p1711, 60 => 60
    | .p626, 25 => 41
    | .p626, 27 => 43
    | .p626, 28 => 44
    | .p626, 30 => 46
    | .p626, 34 => 18
    | .p626, 35 => 19
    | .p626, 49 => 49
    | .p626, 50 => 50
    | .p626, 60 => 60
    | _, _ => 0)

def group (pt : Point) : Finset Face :=
  {slot pt 25, slot pt 27, slot pt 28, slot pt 30, slot pt 34,
   slot pt 35, slot pt 49, slot pt 50, slot pt 60}

def speed (B : Interaction) (q : State) (i : Species) := -B i i * q i

private def scaled (B : Interaction) (q : State) (i j : Species) :=
  (-B i j * q j) / speed B q i

private def M (pt : Point) (B : Interaction) (q : State) (i j : Species) :=
  scaled B q (label pt i) (label pt j)

private structure Shape (C : Interaction) : Prop where
  diag : ∀ i, C i i = 1
  z02 : C 0 2 = 0
  z03 : C 0 3 = 0
  z10 : C 1 0 = 0
  z12 : C 1 2 = 0
  z13 : C 1 3 = 0
  z20 : C 2 0 = 0
  z21 : C 2 1 = 0
  z24 : C 2 4 = 0
  z25 : C 2 5 = 0
  z30 : C 3 0 = 0
  z31 : C 3 1 = 0
  z41 : C 4 1 = 0
  z50 : C 5 0 = 0
  z53 : C 5 3 = 0
  ha : 0 ≤ -C 0 1
  hb : 0 ≤ C 0 4
  hc : 0 ≤ C 0 5
  hd : 0 ≤ C 1 5
  he : 0 ≤ -C 2 3
  hf : 0 ≤ C 3 2
  hh : 0 ≤ -C 3 5
  hg : 0 ≤ -C 3 4
  hj : 0 ≤ -C 4 0
  hk : 0 ≤ C 4 2
  hl : 0 ≤ C 4 3
  hm : 0 ≤ C 4 5
  hn : 0 ≤ -C 5 1
  hp : 0 ≤ -C 5 4
  hu : 0 ≤ -C 1 4
  hv : 0 ≤ -C 5 2
  au : -C 0 1 = 0 ∨ -C 1 4 = 0
  switch_hv : -C 3 5 = 0 ∨ -C 5 2 = 0
  uv : -C 1 4 = 0 ∨ -C 5 2 = 0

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
    zero 0 2 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 0 3 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 1 0 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 1 2 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 1 3 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 2 0 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 2 1 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 2 4 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 2 5 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 3 0 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 3 1 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 4 1 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 5 0 (by dsimp only [sign]; cases pt <;> decide +kernel),
    zero 5 3 (by dsimp only [sign]; cases pt <;> decide +kernel),
    gain 0 1 (by dsimp only [sign]; cases pt <;> decide +kernel),
    loss 0 4 (by dsimp only [sign]; cases pt <;> decide +kernel),
    loss 0 5 (by dsimp only [sign]; cases pt <;> decide +kernel),
    loss 1 5 (by dsimp only [sign]; cases pt <;> decide +kernel),
    gain 2 3 (by dsimp only [sign]; cases pt <;> decide +kernel),
    loss 3 2 (by dsimp only [sign]; cases pt <;> decide +kernel),
    gain 3 5 (by dsimp only [sign]; cases pt <;> decide +kernel),
    gain 3 4 (by dsimp only [sign]; cases pt <;> decide +kernel),
    gain 4 0 (by dsimp only [sign]; cases pt <;> decide +kernel),
    loss 4 2 (by dsimp only [sign]; cases pt <;> decide +kernel),
    loss 4 3 (by dsimp only [sign]; cases pt <;> decide +kernel),
    loss 4 5 (by dsimp only [sign]; cases pt <;> decide +kernel),
    gain 5 1 (by dsimp only [sign]; cases pt <;> decide +kernel),
    gain 5 4 (by dsimp only [sign]; cases pt <;> decide +kernel),
    gain 1 4 (by dsimp only [sign]; cases pt <;> decide +kernel),
    gain 5 2 (by dsimp only [sign]; cases pt <;> decide +kernel),
    ?_,?_,?_⟩
  · have hs : sign 0 1 = 0 ∨ sign 1 4 = 0 := by
      dsimp only [sign]; cases pt <;> decide +kernel
    exact hs.imp (negzero 0 1) (negzero 1 4)
  · have hs : sign 3 5 = 0 ∨ sign 5 2 = 0 := by
      dsimp only [sign]; cases pt <;> decide +kernel
    exact hs.imp (negzero 3 5) (negzero 5 2)
  · have hs : sign 1 4 = 0 ∨ sign 5 2 = 0 := by
      dsimp only [sign]; cases pt <;> decide +kernel
    exact hs.imp (negzero 1 4) (negzero 5 2)

private def params (C : Interaction) (s : Shape C) : Nested.Params :=
  ⟨![1 - (-C 0 1) + (C 0 4) + (C 0 5), 1 - (-C 1 4) + (C 1 5), 1 - (-C 2 3),
     1 + (C 3 2) - (-C 3 4) - (-C 3 5),
     1 - (-C 4 0) + (C 4 2) + (C 4 3) + (C 4 5),
     1 - (-C 5 1) - (-C 5 2) - (-C 5 4)],
   -C 0 1, C 0 4, C 0 5, C 1 5, -C 2 3, C 3 2, -C 3 5, -C 3 4,
   -C 4 0, C 4 2, C 4 3, C 4 5, -C 5 1, -C 5 4, -C 1 4, -C 5 2,
   s.ha, s.hb, s.hc, s.hd, s.he, s.hf, s.hh, s.hg,
   s.hj, s.hk, s.hl, s.hm, s.hn, s.hp, s.hu, s.hv⟩

private theorem normal (C : Interaction) (s : Shape C) : Nested.Normal (params C s) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,s.au,s.switch_hv,s.uv⟩

private def linear (C : Interaction) (x : State) (i : Species) : ℝ :=
  C i 0 * x 0 + (C i 1 * x 1 + (C i 2 * x 2 + (C i 3 * x 3 + (C i 4 * x 4 + C i 5 * x 5))))

private theorem rows {C : Interaction} (s : Shape C) (x : State) (i : Species) :
    linear C (fun j => 1 - x j) i = Nested.row (params C s) x i := by
  have t := normal C s
  have split : ∀ j : Species, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide +kernel
  rcases split i with rfl | rfl | rfl | rfl | rfl | rfl
  · change _ = Nested.g0 (params C s) x
    rw [linear,s.diag,s.z02,s.z03,Nested.g0,t.r0]
    dsimp only [params]
    ring
  · change _ = Nested.g1 (params C s) x
    rw [linear,s.diag,s.z10,s.z12,s.z13,Nested.g1,t.r1]
    dsimp only [params]
    ring
  · change _ = Nested.g2 (params C s) x
    rw [linear,s.diag,s.z20,s.z21,s.z24,s.z25,Nested.g2,t.r2]
    dsimp only [params]
    ring
  · change _ = Nested.g3 (params C s) x
    rw [linear,s.diag,s.z30,s.z31,Nested.g3,t.r3]
    dsimp only [params]
    ring
  · change _ = Nested.g4 (params C s) x
    rw [linear,s.diag,s.z41,Nested.g4,t.r4]
    dsimp only [params]
    ring
  · change _ = Nested.g5 (params C s) x
    rw [linear,s.diag,s.z50,s.z53,Nested.g5,t.r5]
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
    ∃ p : Nested.Params, Nested.Normal p ∧ ∀ (S : Face) (i : Species),
      Nested.row p (population pt B r q S) i =
        formalRate B r S (label pt i) / speed B q (label pt i) := by
  have s := extract pt diag fit hq
  refine ⟨params _ s,normal _ s,?_⟩
  intro S i
  have h : (fun j => residual B r q S (label pt j)) =
      (fun j => 1 - population pt B r q S j) := by
    funext j
    rw [residual,population,Pi.sub_apply,sub_div,div_self (hq _).ne']
  rw [expanded pt hq eq S i,h]
  exact (rows s (population pt B r q S) i).symm

open Lean Elab Command in
run_cmd do
  for decl in #[``model] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.PortfolioNestedResident
