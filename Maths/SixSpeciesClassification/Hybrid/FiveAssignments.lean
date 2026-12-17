import Maths.SixSpeciesClassification.Hybrid.FiveReject
import Maths.SixSpeciesClassification.Hybrid.FiveOptional

/-! The support cover, its 110 rejections and 151 positive placements
imply the five-species assignments for every real matrix. No census
completeness or permutation convention is assumed. -/
namespace Maths.SixSpeciesClassification.Hybrid.Five

open Coverage Maths.Counterexample
open CondensedFacetRules (pattern)
open CondensedFacetTransport (Realizes signed)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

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

/-- p takes template coordinates to ordered coordinates and q reverses it. -/
def placesFive (A N : Nat) (u : Bits) (p q : Vertex → Vertex) : Bool :=
  decide (∀ i, q (p i) = i) && decide (∀ i, p (q i) = i) &&
  decide (∀ i j, i ≠ j → u (slot (p j) (p i)) = true →
    pattern A N i j = if p j < p i then 1 else 2)

theorem assignment_of_placement {A N : Nat} {p q : Vertex → Vertex} {u b : Bits}
    {B : Interaction} (τ : Equiv.Perm Vertex) (shape : SameSigns (matrix b) (relabel τ B))
    (small : Below b u) (check : placesFive A N u p q = true) :
    ∃ a n : Nat, ∃ θ : Equiv.Perm Vertex,
      Realizes a n (relabel θ B) ∧ Optional.Subpattern a n A N := by
  simp only [placesFive, Bool.and_eq_true, decide_eq_true_eq] at check
  obtain ⟨⟨left,right⟩,signs⟩ := check
  let σ : Equiv.Perm Vertex := ⟨p,q,left,right⟩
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
  have realized : Realizes a n (relabel σ (matrix b)) := by
    intro i j
    rw [entry]
    change ProfileACanonical.RealizesSign _ (matrix b (p i) (p j))
    by_cases e : i = j
    · subst j
      norm_num [ProfileACanonical.RealizesSign,matrix,input]
    have ne : p i ≠ p j := σ.injective.ne e
    unfold arc
    by_cases h : p j < p i <;> cases s : b (slot (p j) (p i)) <;>
      norm_num [ProfileACanonical.RealizesSign,matrix,input,e,ne,h,s]
  refine ⟨a,n,σ.trans τ,?_,?_⟩
  · intro i j
    have same := shape (σ i) (σ j)
    have h := realized i j
    refine ⟨?_,fun pos => same.2.mp (h.2.1 pos),fun neg => same.1.mp (h.2.2 neg)⟩
    intro z
    apply le_antisymm
    · exact le_of_not_gt fun pos => (same.2.mpr pos).ne' (h.1 z)
    · exact le_of_not_gt fun neg => (same.1.mpr neg).ne (h.1 z)
  · intro i j
    rw [entry]
    by_cases e : i = j
    · subst j
      exact Or.inr (by simp [pattern])
    by_cases s : arc i j = true
    · exact Or.inr (by simpa only [e,s,↓reduceIte] using (signs i j e (small _ s)).symm)
    · exact Or.inl (by simp [e,s])

private def vertex (w i : ℕ) : Vertex := Fin.ofNat 6 (w / 64 / 8^i % 8)
private def hint (i : ℕ) : ℕ := placementHints[i-110]?.getD 0
private def host (w : ℕ) : ℕ × ℕ := hosts[w%64]?.getD (0,0)

private def pass (i : ℕ) : Bool :=
  let w := hint i
  decide (w % 64 < hosts.length) &&
    placesFive (host w).1 (host w).2 (expand (bits (row rows i).2))
      (fun x => vertex w x.val) (fun x => vertex w (x.val+6))

private theorem placements : ∀ i : Fin 151, pass (i.val+110) = true := by
  decide +kernel

theorem assignments : Block.FiveAssignments hosts := by
  intro A hn hc k padK strong
  obtain ⟨b,σ,hb,shape⟩ := represent A hn hc k padK strong
  obtain ⟨i,lo,hi,fit⟩ := Reject.positive_rows exhaustive b hb
  have ok : pass i = true := by
    have h : pass (i-110+110) = true := placements ⟨i-110,by omega⟩
    rwa [Nat.sub_add_cancel lo] at h
  unfold pass at ok
  obtain ⟨bound,checked⟩ := Bool.and_eq_true_iff.mp ok
  have mem : host (hint i) ∈ hosts := by
    unfold host
    rw [List.getElem?_eq_getElem (of_decide_eq_true bound)]
    exact List.getElem_mem ..
  exact ⟨_,mem,assignment_of_placement σ shape (expand_mono fit.2) checked⟩

theorem five_of_checks
    (checked : ∀ h ∈ hosts, GraphDecision.cycleAccepts (signed h.1 h.2) = true ∧
      Optional.Refuted h.1 h.2) : Block.FiveExclusion :=
  Block.five_of_optional assignments checked

open Lean Elab Command in
run_cmd do
  for decl in #[``assignment_of_placement, ``assignments, ``five_of_checks] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Five
