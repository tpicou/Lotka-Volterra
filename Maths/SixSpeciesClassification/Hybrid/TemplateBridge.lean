import Maths.SixSpeciesClassification.Hybrid.Coverage
import Maths.SixSpeciesClassification.Hybrid.Optional

/-! Pass from a single optional weak-cycle proof to every smaller ordered
support, including placements for which some template arrows disagree with
the chosen order. Such arrows must be absent in the smaller support. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage

open Maths.Counterexample
open CondensedFacetRules (pattern)
open CondensedFacetTransport (Realizes signed)

private def pack : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | m+1, f => 2 * pack m (fun k => f (k+1)) + (f 0).toNat

private theorem read_pack (m : Nat) (f : Nat → Bool) (k : Nat) (lt : k < m) :
    (pack m f).testBit k = f k := by
  induction m generalizing f k with
  | zero => omega
  | succ m ih =>
    rw [pack]
    cases k with
    | zero =>
      rw [Nat.testBit_zero]
      cases h : f 0 <;> simp [Bool.toNat, Nat.add_mod]
    | succ k =>
      rw [Nat.testBit_succ]
      have div (z : Nat) : (2*z+(f 0).toNat)/2 = z := by
        cases f 0
        · change (2*z+0)/2 = z
          omega
        · change (2*z+1)/2 = z
          omega
      rw [div]
      exact ih (fun n => f (n+1)) k (by omega)

private def mask36 (f : Vertex → Vertex → Bool) : Nat :=
  pack 36 fun k => f (Fin.ofNat 6 k) (Fin.ofNat 6 (k / 6))

private theorem read36 (f : Vertex → Vertex → Bool) (i j : Vertex) :
    (mask36 f).testBit (6*j.val+i.val) = f i j := by
  have shift : ∀ i j : Vertex,
      Fin.ofNat 6 (6*j.val+i.val) = i ∧ Fin.ofNat 6 ((6*j.val+i.val)/6) = j := by
    decide +kernel
  unfold mask36
  rw [read_pack _ _ _ (by omega), (shift i j).1, (shift i j).2]

/-- p takes template vertices to ordered host vertices and q is its inverse.
Only the slots permitted by the upper mask need a matching template sign. -/
def places (A N hi : Nat) (p q : Vertex → Vertex) : Bool :=
  decide (∀ i, q (p i) = i) && decide (∀ i, p (q i) = i) &&
  decide (∀ i j, i ≠ j → bits hi (slot (p j) (p i)) = true →
    pattern A N i j = if p j < p i then 1 else 2)

theorem solved_of_template {A N hi : Nat} {p q : Vertex → Vertex}
    (cycles : GraphDecision.cycleAccepts (signed A N) = true)
    (bad : Optional.Refuted A N) (check : places A N hi p q = true) :
    Solved (bits hi) := by
  simp only [places, Bool.and_eq_true, decide_eq_true_eq] at check
  obtain ⟨⟨left,right⟩,signs⟩ := check
  let σ : Equiv.Perm Vertex := ⟨p,q,left,right⟩
  intro b _ small
  let arc := fun i j => b (slot (p j) (p i))
  let a := mask36 arc
  let n := mask36 fun i j => arc i j && decide (p i < p j)
  have entry (i j : Vertex) : pattern a n i j =
      if i = j then 2 else if arc i j then (if p j < p i then 1 else 2) else 0 := by
    unfold pattern a n
    rw [read36,read36]
    by_cases e : i = j
    · simp [e]
    have ne : p i ≠ p j := σ.injective.ne e
    rcases lt_or_gt_of_ne ne with h|h <;> cases arc i j <;> simp [e,h,h.not_gt]
  refine Optional.permanent_of_relabel (a := a) (n := n) ?_ cycles bad (matrix b) σ ?_
  · intro i j
    rw [entry]
    by_cases e : i = j
    · subst j
      exact Or.inr (by simp [pattern])
    by_cases s : arc i j = true
    · exact Or.inr (by simpa only [e,s,↓reduceIte] using (signs i j e (small _ s)).symm)
    · exact Or.inl (by simp [e,s])
  · intro i j
    rw [entry]
    change ProfileACanonical.RealizesSign _ (matrix b (p i) (p j))
    by_cases e : i = j
    · subst j
      norm_num [ProfileACanonical.RealizesSign,matrix,input]
    have ne : p i ≠ p j := σ.injective.ne e
    unfold arc
    by_cases h : p j < p i <;> cases s : b (slot (p j) (p i)) <;>
      norm_num [ProfileACanonical.RealizesSign,matrix,input,e,ne,h,s]

open Lean Elab Command in
run_cmd do
  for decl in #[``solved_of_template] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage
