import Maths.SixSpeciesClassification.CondensedTemplate

/-! Check alignment at an explicit ring size. The original assignment
format and its triangle and quadrangle tests remain unchanged. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.Assignment
open Maths.Counterexample CondensedFacetTransport CondensedFacetRules

def validFor (a : Assignment) (k : RingKey) (n : Nat) [NeZero n] : Bool :=
  a.host.size == n && k.2.1 == n && injects 6 a.species && a.contains k && a.aligned k n

private theorem perm_of_check (n : Nat) [NeZero n] (c : Nat) (ok : injects n c = true) :
    ∃ π : Equiv.Perm (Fin n), ∀ i, π i = mapAt n c i := by
  have inj : Function.Injective (mapAt n c) := by
    simp only [injects,List.all_eq_true,List.mem_finRange,true_implies,Bool.or_eq_true,
      bne_iff_ne,beq_iff_eq] at ok
    exact fun i j e => (ok i j).resolve_left (not_not.mpr e)
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj),fun _ => rfl⟩

/-- Containment checks signed entries after the chosen permutation and,
when the ring order is reversed, transposition. -/
theorem weak_of_contains (a : Assignment) (k : RingKey) (h : a.contains k = true)
    (π σ : Equiv.Perm (Fin 6)) (B : Interaction)
    (hp : ∀ i, π i = mapAt 6 a.species i)
    (hs : Realizes k.1.1 k.1.2 (relabel σ B)) :
    WeakSigns a.host.arcs a.host.neg (mapped (Matrix.of (-B)) σ π a.rev) := by
  let sign := pattern a.host.arcs a.host.neg
  have matchAt (i j : Fin 6) :
      let s := if a.rev then sign (π j) (π i) else sign (π i) (π j)
      (s = 2 → 0 ≤ -B (σ i) (σ j)) ∧ (s = 1 → -B (σ i) (σ j) ≤ 0) ∧
      (s = 0 → -B (σ i) (σ j) = 0) := by
    have sub := List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange _)) j
      (List.mem_finRange _)
    simp only [Bool.or_eq_true,beq_iff_eq,← hp] at sub
    have r := hs i j
    change ProfileACanonical.RealizesSign _ (B (σ i) (σ j)) at r
    rcases sub with zero | eq
    · simp [r.1 zero]
    · exact ⟨fun e => neg_nonneg.mpr ((r.2.2 (eq.trans e)).le),
        fun e => neg_nonpos.mpr ((r.2.1 (eq.trans e)).le),fun e => neg_eq_zero.mpr (r.1 (eq.trans e))⟩
  intro i j
  obtain ⟨i,rfl⟩ := π.surjective i
  obtain ⟨j,rfl⟩ := π.surjective j
  cases rev : a.rev
  · simpa only [mapped,Matrix.of_apply,rev,Bool.false_eq_true,ite_false,Equiv.symm_apply_apply,
      Pi.neg_apply,sign] using matchAt i j
  · simpa only [mapped,Matrix.of_apply,rev,ite_true,Equiv.symm_apply_apply,Pi.neg_apply,sign]
      using matchAt j i

/-- Transport the estimate for any specified positive ring size. -/
theorem provides_of_validFor (a : Assignment) (k : RingKey) (n : Nat) [NeZero n]
    (ok : a.validFor k n = true) (bound : a.host.Bound) : Provides k := by
  intro m _ len row spec moves σ B signs principal
  simp only [validFor,Bool.and_eq_true_iff,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨size,arity⟩,perm⟩,sub⟩,test⟩ := ok
  have same : m = n := len.symm.trans arity
  have aligned' : a.aligned k m = true := by cases same; exact test
  obtain ⟨π,hπ⟩ := perm_of_check _ _ perm
  obtain ⟨inj,ordered⟩ := Bool.and_eq_true_iff.mp aligned'
  obtain ⟨ρ,hρ⟩ := perm_of_check _ _ inj
  let t := (ρ.symm.toEmbedding.trans row).trans π.toEmbedding
  have matchRow (i) : π (row i) = t (ρ i) := by simp [t]
  have idRow (i) : (t i).val = i.val := by
    obtain ⟨j,rfl⟩ := ρ.surjective i
    rw [← matchRow,hπ,spec,hρ]
    exact eq_of_beq (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ordered j (List.mem_finRange _))).1
  have steps (i) : ρ (finRotate m i) = (if a.rev then (finRotate m).symm else finRotate m) (ρ i) := by
    rw [hρ,hρ]
    exact eq_of_beq (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ordered i (List.mem_finRange _))).2
  exact transport_ring (Matrix.of (-B)) row t (finRotate m) σ π ρ a.rev matchRow steps
    (bound m (size.trans same.symm) t idRow moves _ (a.weak_of_contains k sub π σ B hπ signs)
      (mapped_principal _ _ _ _ principal))

end Maths.SixSpeciesClassification.CondensedReturns.Assignment
