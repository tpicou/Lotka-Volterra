import Maths.SixSpeciesClassification.Hybrid.LastThreePaths

/-! Exact retained clauses, including their order, are checked
against the two-direction tree encoding. Hint codes choose a row.
The kernel compares the row and checks every distinctness condition. -/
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

def decode (n : Nat) : Rule :=
  let kind := n%10
  let rev := decide (n/10%2 = 1)
  let s := Fin.ofNat 63 (n/20)
  let t := Fin.ofNat 63 (n/1260)
  let k := Fin.ofNat 5 (n/79380)
  match kind with
  | 0 => .someRoot
  | 1 => .active s
  | 2 => .unique s t
  | 3 => .edge rev s t
  | 4 => .ge rev s t k
  | 5 => .both rev s t k
  | 6 => .neither rev s t k
  | 7 => .last rev s t true
  | 8 => .last rev s t false
  | _ => .step rev s

def check (d : Layout) : List Nat → Clauses → Bool
  | [], [] => true
  | n :: ns, c :: cs => valid (decode n) && row d (decode n) == c && check d ns cs
  | _, _ => false

theorem check_sound {d : Layout} {b : Vertex} {hints : List Nat} {cs : Clauses}
    (e : Strong B r a) (p : Primaries B r a w v) (hb : a (state b))
    (flags : Interprets d B r a b v) (ok : check d hints cs = true) : All v cs := by
  induction hints generalizing cs with
  | nil =>
    cases cs with
    | nil => intro c hc; contradiction
    | cons => contradiction
  | cons n ns ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
      intro t ht
      rcases List.mem_cons.mp ht with rfl|tail
      · rw [← ok.1.2]
        exact row_sound e p hb flags _ ok.1.1
      · exact ih ok.2 _ tail

theorem extension {d : Layout} {hints : List Nat} {cs : Clauses}
    (e : Strong B r a) (p : Primaries B r a w v) (ok : check d hints cs = true) :
    ∃ u, (∀ n, n < d.first + 192 ∨ d.first + 47883 ≤ n → (u n ↔ v n)) ∧ All u cs := by
  obtain ⟨S,hs⟩ := e.live
  obtain ⟨b,eq⟩ := vertex_of_active e hs
  have hb : a (state b) := eq.symm ▸ hs
  let u := inputs d B r a b v
  have keep : ∀ n, n < d.first + 192 ∨ d.first + 47883 ≤ n → (u n ↔ v n) :=
    fun _ hn => inputs_keep hn
  have prim : Primaries B r a w u := by
    apply p.of_agree
    intro n hn
    have hi := d.large
    have lo := d.separate
    exact keep n (.inl (by omega))
  exact ⟨u,keep,check_sound e prim hb inputs_spec ok⟩

end Tree

open Lean Elab Command in
run_cmd do
  for decl in #[``Tree.check_sound,``Tree.extension] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Core
