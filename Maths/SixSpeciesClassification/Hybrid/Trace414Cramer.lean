import Maths.SixSpeciesClassification.Hybrid.Trace414Products
import Maths.SixSpeciesClassification.Hybrid.MinorAtoms

/-! Interpret the entire Cramer block in exactly the valuation of the
wall and product clauses. Negative pairs assert incompatibility only.
The two possible atom implications are verified individually. -/
namespace Maths.SixSpeciesClassification.Hybrid.Trace414
open Maths.Counterexample TraceBlocks
open AveragedFamilyClauses (Literal holds)
open MinorDictionary414 (table)
open MinorIncidence (atomTruth speciesAt faceAt negativeAt)
open MinorSigns (Columns strict basisColumns value)
open ProfileARowCertificates (maskFace)
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def Opposed (d e : MinorLinks.Meaning) : Bool :=
  decide (∀ i, d.columns i = e.columns i) && decide (d.negative ≠ e.negative)

def opposite (a b : Nat) : Bool :=
  match table a, table b with
  | some d, some e => Opposed d e
  | _, _ => false

def numerator (a : Nat) : Columns :=
  Function.update (basisColumns (maskFace (faceAt a))) (speciesAt a) 12

/-- Only a candidate permutation. MinorLinks.fits checks the bijection,
the labels, sorting and sign even if this calculation were incorrect. -/
def position (c : Columns) (i : Species) : Species :=
  ⟨((List.finRange 6).filter fun j => decide (c j < c i)).length % 6,
    Nat.mod_lt _ (by decide)⟩

def sameSlot (a b : Nat) : Bool :=
  decide (1 ≤ a ∧ a ≤ 768) && match table b with
  | some d => MinorLinks.fits (numerator a) (negativeAt a) (position (numerator a)) d
  | none => false

def cramerCheck : List Literal → Bool
  | [(a,false),(b,false)] => opposite a b
  | [(a,false),(b,true)] => sameSlot a b
  | [(a,true),(b,false)] => sameSlot a b
  | _ => false

def Low (v : Nat → Prop) (B : Interaction) (r : State) : Prop :=
  ∀ n, 1 ≤ n → n ≤ 768 → (v n ↔ atomTruth B r n)

variable {v : Nat → Prop} {B : Interaction} {r : State}

theorem different (h : MinorLinks.Binds table v B r) {a b : Nat}
    (ok : opposite a b = true) : v a → ¬ v b := by
  intro va vb
  unfold opposite at ok
  split at ok
  · rename_i d e hd he
    simp only [Opposed,Bool.and_eq_true,decide_eq_true_eq] at ok
    have eq : d.columns = e.columns := funext ok.1
    have x := (h a d hd).mp va
    have y := (h b e he).mp vb
    rw [eq] at x
    have ne := ok.2
    cases ha : d.negative <;> cases hb : e.negative <;>
      simp [ha,hb,strict] at ne x y
    · exact x.not_gt y
    · exact y.not_gt x
  · contradiction

theorem agree (h : MinorLinks.Binds table v B r) (low : Low v B r) {a b : Nat}
    (ok : sameSlot a b = true) : v a ↔ v b := by
  simp only [sameSlot,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨lo,hi⟩,ok⟩ := ok
  split at ok
  · rename_i d hd
    exact (low a lo hi).trans ((h b d hd).trans
      (MinorLinks.fits_strict B r _ _ _ d ok)).symm
  · contradiction

theorem cramer_checked : cramer.length = 433 ∧ cramer.all cramerCheck = true :=
  ⟨sizes.2.2.1,by decide +kernel⟩

theorem cramer_sound (h : MinorLinks.Binds table v B r) (low : Low v B r) :
    All v cramer := by
  intro c hc
  have ok := List.all_eq_true.mp cramer_checked.2 c hc
  unfold cramerCheck at ok
  split at ok
  · rename_i a b
    by_cases x : v a
    · exact ⟨(b,false),by simp, different h ok x⟩
    · exact ⟨(a,false),by simp,x⟩
  · rename_i a b
    by_cases x : v a
    · exact ⟨(b,true),by simp,(agree h low ok).mp x⟩
    · exact ⟨(a,false),by simp,x⟩
  · rename_i a b
    by_cases x : v b
    · exact ⟨(a,true),by simp,(agree h low ok).mpr x⟩
    · exact ⟨(b,false),by simp,x⟩
  · contradiction

theorem exclude_cramer {base : Nat → Prop}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits MinorDictionary414.key B)
    (low : Low base B r) (active : WallClauses.Active base B r)
    (hw : All base weak)
    (rest : All (MinorProducts414.truth base B r) ProductTrace414.leftover) : False := by
  apply exclude_products diag fit active hw _ rest
  apply cramer_sound (MinorProducts414.bindings base B r).2
  intro n lo hi
  exact (MinorProducts414.lower base B r n (by omega)).trans (low n lo hi)

open Lean Elab Command in
run_cmd do
  for decl in #[``different,``agree,``cramer_checked,``cramer_sound,``exclude_cramer] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Trace414
