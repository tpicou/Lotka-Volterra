import Maths.SixSpeciesClassification.Hybrid.NestedDecode
import Maths.SixSpeciesClassification.Hybrid.CAAllLaw

/-! Point 1832 in the population variables A through F.
Only the growth rows need rescaling. -/
namespace Maths.SixSpeciesClassification.Hybrid.PortfolioCAResident
open Maths.Counterexample
open ProfileAFormalFaces (formalFace formalRate formalFace_absent formalRate_resident_of_principal)
open ProfileARowCertificates (maskFace)
open Joint60Support.Species
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 10000
set_option Elab.async false

abbrev Label := Joint60Support.Species

def label : Label → Species
  | A => 1
  | B => 3
  | C => 4
  | D => 0
  | E => 2
  | F => 5

theorem label_idx (j : Label) : (label j).val = CAAll.idx j := by cases j <;> rfl

theorem onto (j : Species) : ∃ i, label i = j := by
  have split : ∀ k : Species, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by decide +kernel
  rcases split j with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨D,rfl⟩
  · exact ⟨A,rfl⟩
  · exact ⟨E,rfl⟩
  · exact ⟨B,rfl⟩
  · exact ⟨C,rfl⟩
  · exact ⟨F,rfl⟩

def key : ℕ × ℕ := (0x723d12164,0x23802000)

abbrev Fits := PortfolioNestedResident.Fits

def group : Finset Face :=
  {maskFace 43, maskFace 51, maskFace 22, maskFace 23, maskFace 54,
   maskFace 44, maskFace 45, maskFace 46, maskFace 60}

def speed (K : Interaction) (i : Species) := -K i i

private def scaled (K : Interaction) (i j : Species) := -K i j / speed K i

private structure Shape (N : Interaction) : Prop where
  diag : ∀ i, N i i = 1
  z02 : N 0 2 = 0
  z03 : N 0 3 = 0
  z05 : N 0 5 = 0
  z10 : N 1 0 = 0
  z13 : N 1 3 = 0
  z15 : N 1 5 = 0
  z24 : N 2 4 = 0
  z30 : N 3 0 = 0
  z31 : N 3 1 = 0
  z32 : N 3 2 = 0
  z34 : N 3 4 = 0
  z40 : N 4 0 = 0
  z41 : N 4 1 = 0
  z51 : N 5 1 = 0
  z52 : N 5 2 = 0
  ha : 0 ≤ N 1 4
  hb : 0 ≤ N 1 2
  hd : 0 ≤ -N 3 5
  he : 0 ≤ -N 4 3
  hf : 0 ≤ -N 4 2
  hg : 0 ≤ -N 4 5
  hh : 0 ≤ N 0 4
  hj : 0 ≤ -N 2 1
  hk : 0 ≤ -N 2 0
  hl : 0 ≤ N 5 3
  hm : 0 ≤ N 5 4
  hn : 0 ≤ -N 5 0
  ho : 0 ≤ -N 2 3
  hp : 0 ≤ -N 0 1
  ht : 0 ≤ -N 2 5

private theorem extract {K : Interaction} (diag : ∀ i, K i i < 0) (fit : Fits key K) :
    Shape (scaled K) := by
  have pos (i : Species) : 0 < speed K i := neg_pos.mpr (diag i)
  let sign := PortfolioNestedResident.signAt key.1 key.2
  have zero (i j : Species) (h : sign i j = 0) : scaled K i j = 0 := by
    have z : K i j = 0 := (fit i j).elim id (fun g => g.1 h)
    rw [scaled,z,neg_zero,zero_div]
  have gain (i j : Species) (h : sign i j = 1) : 0 ≤ -scaled K i j := by
    have v : 0 ≤ K i j := (fit i j).elim (fun z => z.ge) (fun g => (g.2.1 h).le)
    exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr v) (pos i).le)
  have loss (i j : Species) (h : sign i j = 2) : 0 ≤ scaled K i j := by
    have v : K i j ≤ 0 := (fit i j).elim (fun z => z.le) (fun g => (g.2.2 h).le)
    exact div_nonneg (neg_nonneg.mpr v) (pos i).le
  exact ⟨fun i => div_self (pos i).ne',
    zero 0 2 (by dsimp only [sign]; decide +kernel),
    zero 0 3 (by dsimp only [sign]; decide +kernel),
    zero 0 5 (by dsimp only [sign]; decide +kernel),
    zero 1 0 (by dsimp only [sign]; decide +kernel),
    zero 1 3 (by dsimp only [sign]; decide +kernel),
    zero 1 5 (by dsimp only [sign]; decide +kernel),
    zero 2 4 (by dsimp only [sign]; decide +kernel),
    zero 3 0 (by dsimp only [sign]; decide +kernel),
    zero 3 1 (by dsimp only [sign]; decide +kernel),
    zero 3 2 (by dsimp only [sign]; decide +kernel),
    zero 3 4 (by dsimp only [sign]; decide +kernel),
    zero 4 0 (by dsimp only [sign]; decide +kernel),
    zero 4 1 (by dsimp only [sign]; decide +kernel),
    zero 5 1 (by dsimp only [sign]; decide +kernel),
    zero 5 2 (by dsimp only [sign]; decide +kernel),
    loss 1 4 (by dsimp only [sign]; decide +kernel),
    loss 1 2 (by dsimp only [sign]; decide +kernel),
    gain 3 5 (by dsimp only [sign]; decide +kernel),
    gain 4 3 (by dsimp only [sign]; decide +kernel),
    gain 4 2 (by dsimp only [sign]; decide +kernel),
    gain 4 5 (by dsimp only [sign]; decide +kernel),
    loss 0 4 (by dsimp only [sign]; decide +kernel),
    gain 2 1 (by dsimp only [sign]; decide +kernel),
    gain 2 0 (by dsimp only [sign]; decide +kernel),
    loss 5 3 (by dsimp only [sign]; decide +kernel),
    loss 5 4 (by dsimp only [sign]; decide +kernel),
    gain 5 0 (by dsimp only [sign]; decide +kernel),
    gain 2 3 (by dsimp only [sign]; decide +kernel),
    gain 0 1 (by dsimp only [sign]; decide +kernel),
    gain 2 5 (by dsimp only [sign]; decide +kernel)⟩

private def params (K : Interaction) (r : State) (N : Interaction) (s : Shape N) : CA.Parameters :=
  ⟨fun i => r (label i) / speed K (label i),
   N 1 4, N 1 2, -N 3 5, -N 4 3, -N 4 2, -N 4 5, N 0 4, -N 2 1, -N 2 0, N 5 3, N 5 4, -N 5 0, -N 2 3, -N 0 1, -N 2 5,
   s.ha, s.hb, s.hd, s.he, s.hf, s.hg, s.hh, s.hj, s.hk, s.hl, s.hm, s.hn, s.ho, s.hp, s.ht⟩

private def linear (N : Interaction) (v : State) (i : Species) : ℝ :=
  N i 0 * v 0 + (N i 1 * v 1 + (N i 2 * v 2 + (N i 3 * v 3 + (N i 4 * v 4 + N i 5 * v 5))))

private theorem rows (K : Interaction) (r : State) (N : Interaction) (s : Shape N)
    (v : State) (i : Label) :
    CA.rate (params K r N s) (fun j => v (label j)) i =
      r (label i) / speed K (label i) - linear N v (label i) := by
  cases i
  · simp only [CA.rate,params,linear,label,s.diag,s.z10,s.z13,s.z15]
    ring
  · simp only [CA.rate,params,linear,label,s.diag,s.z30,s.z31,s.z32,s.z34]
    ring
  · simp only [CA.rate,params,linear,label,s.diag,s.z40,s.z41]
    ring
  · simp only [CA.rate,params,linear,label,s.diag,s.z02,s.z03,s.z05]
    ring
  · simp only [CA.rate,params,linear,label,s.diag,s.z24]
    ring
  · simp only [CA.rate,params,linear,label,s.diag,s.z51,s.z52]
    ring

theorem model {K : Interaction} (r : State) (diag : ∀ i, K i i < 0) (fit : Fits key K) :
    ∃ p, ∀ (S : Face) (i : Label), CA.rate p (fun j => formalFace K r S (label j)) i =
      formalRate K r S (label i) / speed K (label i) := by
  have sh := extract diag fit
  refine ⟨params K r _ sh,?_⟩
  intro S i
  rw [rows]
  have h (k : Species) : formalRate K r S k / speed K k =
      r k / speed K k - ∑ j, scaled K k j * formalFace K r S j := by
    change (r k + ∑ j, K k j * formalFace K r S j) / speed K k = _
    rw [add_div,Finset.sum_div,sub_eq_add_neg,← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [scaled,div_mul_eq_mul_div,neg_mul,neg_div,neg_neg]
  rw [h]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl

open Lean Elab Command in
run_cmd do
  for decl in #[``label_idx, ``onto, ``model] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.PortfolioCAResident
