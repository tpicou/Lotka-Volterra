import Maths.SixSpeciesClassification.Hybrid.LastThreeRanks
import Maths.SixSpeciesClassification.Hybrid.LastThreeAux

/-! The two six-bit path comparisons use disjoint auxiliary ranges.
The clause encoding descends from bit 5 to bit 0. A comparison flag
certifies the corresponding suffix, including its highest remaining bit. -/
namespace Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Core
open Maths.Counterexample
open ProfileARowCertificates (maskFace)
open ProfileAUVWMixtures (Mask resident)
open ProfileAUVWGeometry (present_iff)
open ProfileAUVWClauses (Atom flag faces)
open AveragedFamilyClauses (Literal holds)
open TraceBlocks (Clauses All)
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

variable {B : Interaction} {r : State} {a : Face → Prop} {w : Face → ℝ} {v u : Nat → Prop}

namespace Tree
abbrev Vertex := Fin 63
abbrev mask (s : Vertex) : Mask := s.castSucc
abbrev state (s : Vertex) : Face := maskFace s.val
abbrev Level := Fin 6
abbrev Score := Fin 64

def high (x : Score) (k : Level) : Prop := 2^k.val ≤ x.val % (2*2^k.val)
def greater (x y : Score) (k : Level) : Prop :=
  y.val % (2*2^k.val) < x.val % (2*2^k.val)

theorem greatest (x y : Score) : greater x y 5 ↔ y < x := by
  change y.val % 64 < x.val % 64 ↔ y.val < x.val
  rw [Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt]

theorem lowest {x y : Score} (h : greater x y 0) : high x 0 ∧ ¬ high y 0 := by
  change y.val % 2 < x.val % 2 at h
  change 1 ≤ x.val % 2 ∧ ¬1 ≤ y.val % 2
  omega

theorem monotone {x y : Score} {k : Level} (h : greater x y k) (hy : high y k) : high x k :=
  le_trans hy (le_of_lt h)

theorem down {x y : Score} {k : Fin 5} (h : greater x y k.succ)
    (same : high x k.succ ↔ high y k.succ) : greater x y k.castSucc := by
  fin_cases k <;> norm_num [greater,high] at h same ⊢ <;> omega

inductive Cell where
  | root (s : Vertex)
  | digit (rev : Bool) (s : Vertex) (k : Level)
  | cmp (rev : Bool) (s t : Vertex) (k : Level)

def ok : Cell → Prop
  | .cmp _ s t _ => s ≠ t
  | _ => True

def offset (rev : Bool) : Nat := if rev then 23877 else 63
def skip (s t : Vertex) : Nat := if t.val < s.val then t.val else t.val - 1
def index : Cell → Nat
  | .root s => s.val
  | .digit rev s k => offset rev + 6 * s.val + k.val
  | .cmp rev s t k => offset rev + 378 + 6 * (62 * s.val + skip s t) + (5-k.val)

theorem skip_lt {s t : Vertex} (_diff : s ≠ t) : skip s t < 62 := by
  unfold skip
  split <;> omega

theorem skip_inj {s t u : Vertex} (ht : s ≠ t) (hu : s ≠ u)
    (eq : skip s t = skip s u) : t = u := by
  unfold skip at eq
  have ht' : s.val ≠ t.val := fun h => ht (Fin.ext h)
  have hu' : s.val ≠ u.val := fun h => hu (Fin.ext h)
  apply Fin.ext
  split_ifs at eq <;> omega

theorem index_lt {x : Cell} (hx : ok x) : index x < 47691 := by
  cases x with
  | root s => exact lt_trans s.isLt (by decide)
  | digit rev s k => cases rev <;> simp only [index,offset,Bool.false_eq_true,ite_false,ite_true] <;> omega
  | cmp rev s t k =>
    have lt := skip_lt (s := s) (t := t) hx
    cases rev <;> simp only [index,offset,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem index_inj {x y : Cell} (hx : ok x) (hy : ok y) (eq : index x = index y) : x = y := by
  cases x with
  | root s =>
    cases y with
    | root t => exact congrArg Cell.root (Fin.ext eq)
    | digit rev t k => cases rev <;> simp [index,offset] at eq <;> omega
    | cmp rev t u k => cases rev <;> simp [index,offset] at eq <;> omega
  | digit rev s k =>
    cases y with
    | root t => cases rev <;> simp [index,offset] at eq <;> omega
    | digit rev' t j =>
      have same : rev = rev' := by
        cases rev <;> cases rev' <;> first | rfl | (simp [index,offset] at eq; omega)
      subst rev'
      simp only [index] at eq
      have st : s = t := Fin.ext (by omega)
      have kj : k = j := Fin.ext (by omega)
      rw [st,kj]
    | cmp rev' t u j =>
      have lt := skip_lt (s := t) (t := u) hy
      cases rev <;> cases rev' <;> simp [index,offset] at eq <;> omega
  | cmp rev s t k =>
    have lt := skip_lt (s := s) (t := t) hx
    cases y with
    | root u => cases rev <;> simp [index,offset] at eq <;> omega
    | digit rev' u j => cases rev <;> cases rev' <;> simp [index,offset] at eq <;> omega
    | cmp rev' u z j =>
      have lt' := skip_lt (s := u) (t := z) hy
      have same : rev = rev' := by
        cases rev <;> cases rev' <;> first | rfl | (simp [index,offset] at eq; omega)
      subst rev'
      simp only [index] at eq
      have su : s = u := Fin.ext (by omega)
      subst u
      have tz : t = z := skip_inj hx hy (by omega)
      have kj : k = j := Fin.ext (by omega)
      rw [tz,kj]

def id (d : Layout) (x : Cell) : Nat := d.first + 192 + index x

def rank (B : Interaction) (r : State) (a : Face → Prop) (b : Vertex)
    (rev : Bool) (s : Vertex) := order B r a (state b) rev (state s)

def meaning (B : Interaction) (r : State) (a : Face → Prop) (b : Vertex) : Cell → Prop
  | .root s => s = b
  | .digit rev s k => high (rank B r a b rev s) k
  | .cmp rev s t k =>
    oriented B r a rev (state s) (state t) ∧ greater (rank B r a b rev s) (rank B r a b rev t) k

def inputs (d : Layout) (B : Interaction) (r : State) (a : Face → Prop) (b : Vertex)
    (v : Nat → Prop) (n : Nat) : Prop :=
  if d.first + 192 ≤ n ∧ n < d.first + 47883 then
    ∃ x, ok x ∧ id d x = n ∧ meaning B r a b x
  else v n

variable {b : Vertex} {d : Layout}

def Interprets (d : Layout) (B : Interaction) (r : State) (a : Face → Prop)
    (b : Vertex) (v : Nat → Prop) : Prop :=
  ∀ x, ok x → (v (id d x) ↔ meaning B r a b x)

theorem inputs_spec : Interprets d B r a b (inputs d B r a b v) := by
  intro x hx
  have h := index_lt hx
  rw [inputs,ite_eq_left (by unfold id; omega)]
  constructor
  · rintro ⟨y,hy,eq,oky⟩
    have same := index_inj hy hx (Nat.add_left_cancel eq)
    exact same ▸ oky
  · exact fun h => ⟨x,hx,rfl,h⟩

theorem inputs_keep {n : Nat} (hn : n < d.first + 192 ∨ d.first + 47883 ≤ n) :
    inputs d B r a b v n ↔ v n := by
  rw [inputs,ite_eq_right (by omega)]
end Tree

open Lean Elab Command in
run_cmd do
  for decl in #[``Tree.greatest,``Tree.lowest,``Tree.monotone,``Tree.down,``Tree.index_lt,``Tree.index_inj,``Tree.inputs_spec,``Tree.inputs_keep] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Core
