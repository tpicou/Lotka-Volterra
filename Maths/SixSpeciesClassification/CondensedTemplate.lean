import Maths.SixSpeciesClassification.CondensedGroupReduction
import Maths.SixSpeciesClassification.CondensedRingTransport
import Maths.SixSpeciesClassification.CondensedRingSpecialization

/-! Allow extra nonzero positions in a template, and let their magnitudes
specialize to zero. Transposition reverses the oriented species ring. -/
namespace Maths.SixSpeciesClassification.CondensedReturns
open Maths.Counterexample CondensedFacetTransport CondensedFacetRules

structure Template where
  size : Nat
  arcs : Nat
  neg : Nat
  deriving DecidableEq

def Template.Bound (u : Template) : Prop :=
  ∀ (n : Nat) [NeZero n], u.size = n → ∀ row : Fin n ↪ Fin 6,
    (∀ i, (row i).val = i.val) → (∀ i, i ≠ finRotate n i) →
    ∀ A : Matrix (Fin 6) (Fin 6) ℝ, WeakSigns u.arcs u.neg A →
      PrincipalGrowth.PrincipalPositive 6 A →
      RingEstimate row (finRotate n) (fun i j => A⁻¹ i j)

structure Assignment where
  host : Template
  rev : Bool
  species : Nat
  slots : Nat

namespace Assignment
def mapAt (n : Nat) [NeZero n] (code : Nat) (i : Fin n) : Fin n := readIndex code i.val

def injects (n : Nat) [NeZero n] (c : Nat) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    mapAt n c i != mapAt n c j || i == j

private theorem is_perm (n : Nat) [NeZero n] (c : Nat) (ok : injects n c = true) :
    ∃ π : Equiv.Perm (Fin n), ∀ i, π i = mapAt n c i := by
  have inj : Function.Injective (mapAt n c) := by
    simp only [injects,List.all_eq_true,List.mem_finRange,true_implies,Bool.or_eq_true,
      bne_iff_ne,beq_iff_eq] at ok
    exact fun i j e => (ok i j).resolve_left (not_not.mpr e)
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj),fun _ => rfl⟩

variable (a : Assignment) (k : RingKey)

def contains : Bool :=
  (List.finRange 6).all fun i => (List.finRange 6).all fun j =>
    let π := mapAt 6 a.species
    let s := pattern k.1.1 k.1.2 i j
    s == 0 || s == if a.rev then pattern a.host.arcs a.host.neg (π j) (π i)
      else pattern a.host.arcs a.host.neg (π i) (π j)

def aligned (n : Nat) [NeZero n] : Bool :=
  injects n a.slots && (List.finRange n).all fun i =>
    let ρ := mapAt n a.slots
    (mapAt 6 a.species (readIndex k.2.2 i.val)).val == (ρ i).val &&
    ρ (finRotate n i) == (if a.rev then (finRotate n).symm else finRotate n) (ρ i)

def valid : Bool :=
  a.host.size == k.2.1 && injects 6 a.species && a.contains k &&
    if k.2.1 == 3 then a.aligned k 3 else k.2.1 == 4 && a.aligned k 4

private theorem weak (h : a.contains k = true) (π σ : Equiv.Perm (Fin 6)) (B : Interaction)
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
    · simp [(r.1 zero)]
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

theorem provides (h : a.valid k = true) (bound : a.host.Bound) : Provides k := by
  intro n nz len row spec moves σ B signs principal
  simp only [valid,Bool.and_eq_true_iff,beq_iff_eq] at h
  obtain ⟨⟨⟨size,perm⟩,sub⟩,test⟩ := h
  obtain ⟨π,hπ⟩ := is_perm _ _ perm
  have aligned' : a.aligned k n = true := by
    split at test
    next h =>
      have same : n = 3 := len.symm.trans h
      cases same
      exact test
    next _ =>
      obtain ⟨four,done⟩ := Bool.and_eq_true_iff.mp test
      have same : n = 4 := len.symm.trans (eq_of_beq four)
      cases same
      exact done
  obtain ⟨inj,ordered⟩ := Bool.and_eq_true_iff.mp aligned'
  obtain ⟨ρ,hρ⟩ := is_perm _ _ inj
  let t := (ρ.symm.toEmbedding.trans row).trans π.toEmbedding
  have matchRow (i) : π (row i) = t (ρ i) := by simp [t]
  have idRow (i) : (t i).val = i.val := by
    obtain ⟨j,rfl⟩ := ρ.surjective i
    rw [← matchRow,hπ,spec,hρ]
    exact eq_of_beq (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ordered j (List.mem_finRange _))).1
  have steps (i) : ρ (finRotate n i) = (if a.rev then (finRotate n).symm else finRotate n) (ρ i) := by
    rw [hρ,hρ]
    exact eq_of_beq (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ordered i (List.mem_finRange _))).2
  exact transport_ring (Matrix.of (-B)) row t (finRotate n) σ π ρ a.rev matchRow steps
    (bound n (size.trans len) t idRow moves _ (a.weak k sub π σ B hπ signs)
      (mapped_principal _ _ _ _ principal))

end Assignment

def placed (qs : List RingKey) (hosts : List Template) (assignments : List Assignment) : Bool :=
  qs.length == assignments.length &&
    (qs.zip assignments).all (fun (q,a) => hosts.contains a.host && a.valid q)

theorem provide_all {qs : List RingKey} {hosts : List Template} {assignments : List Assignment}
    (ok : placed qs hosts assignments = true) (bounds : ∀ u ∈ hosts, u.Bound) :
    ∀ k ∈ qs, Provides k := by
  intro k hk
  obtain ⟨len,tests⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hk
  have hj : i < assignments.length := by rwa [← eq_of_beq len]
  have mem : (qs[i],assignments[i]) ∈ qs.zip assignments :=
    List.mem_iff_getElem.mpr ⟨i,by simp [List.length_zip,hi,hj],by simp⟩
  obtain ⟨inside,h⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp tests _ mem)
  exact Assignment.provides _ _ h (bounds _ (List.contains_iff_mem.mp inside))

end Maths.SixSpeciesClassification.CondensedReturns
