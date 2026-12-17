import Maths.SixSpeciesClassification.PermanenceContract
import Maths.SixSpeciesClassification.CertificateOrbits
import Maths.SixSpeciesClassification.PermanenceEquivalence

/-! The first 36 certificate proofs, with a common interface on signed
keys that permits arbitrary simultaneous relabelling. -/
namespace Maths.SixSpeciesClassification.InitialCertificateRows
open Maths.Counterexample CondensedFacetTransport CondensedFacetRules
open RelayChain.Obstructions (Admissible)

inductive Family where
  | profile (u v w : Bool)
  | distinct (o : Fin 16)
  | averaged (o : Fin 8)
  | ordered (o : Fin 4)

def Family.key : Family → Nat × Nat
  | .profile u v w =>
    match ProfileAFamily.relative u v w with
    | none => (ProfileACanonical.supportKey, ProfileACanonical.negativeKey)
    | some k => ProfileAUVWRealization.keys k
  | .distinct o => DistinctCensus.keys o
  | .averaged o => AveragedFamilyPermanence.keys o
  | .ordered o => OrderedLossFamily.censusKey o

def tags : List Family :=
  [.profile false false false, .profile true false false,
   .profile false true false, .profile false false true,
   .profile true true false, .profile true false true,
   .profile false true true, .profile true true true] ++
   List.ofFn Family.distinct ++ List.ofFn Family.averaged ++ List.ofFn Family.ordered

def keys := tags.map Family.key

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem profile_signs (u v w : Bool) :
    ∀ i j, ProfileAFamily.canonical u v w i j =
      pattern (Family.profile u v w).key.1 (Family.profile u v w).key.2 i j := by
  cases u <;> cases v <;> cases w <;> decide +kernel

theorem canonical (t : Family) (A : Interaction) (h : Realizes t.key.1 t.key.2 A) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  cases t with
  | profile u v w =>
    apply profile_a_common u v w
    intro i j
    rw [profile_signs]
    exact h i j
  | distinct o => exact distinct_common o h
  | averaged o => exact averaged_common o h
  | ordered o => exact ordered_loss_common o h

theorem checked : keys.length = 36 ∧ keys.Nodup ∧
    ∀ k ∈ keys, GraphDecision.cycleAccepts (signed k.1 k.2) = true := by
  decide +kernel

/-- For a cycle-admissible sign key, a canonical permanence proof applies
to every simultaneous relabelling. The existence clause is recovered
using admissibility in the original labelling. -/
theorem transport {k : Nat × Nat} {σ : Equiv.Perm (Fin 6)} {A : Interaction}
    (matchA : Realizes k.1 k.2 (relabel σ A))
    (cycles : GraphDecision.cycleAccepts (signed k.1 k.2) = true)
    (permanent : Maths.LotkaVolterra.QualitativelyPermanent (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  have hn (i : Fin 6) : A i i < 0 := by
    obtain ⟨j,rfl⟩ := σ.surjective i
    exact diagonal matchA j
  have sub : RelayChain.Obstructions.Embeds (graph A hn)
      (graph (relabel σ A) (diagonal matchA)) := by
    refine ⟨σ.symm.toEmbedding,?_⟩
    change ∀ i j : Fin 6, i ≠ j →
      (0 < A i j → 0 < A (σ (σ.symm i)) (σ (σ.symm j))) ∧
      (A i j < 0 → A (σ (σ.symm i)) (σ (σ.symm j)) < 0)
    simp
  have ha : Admissible (graph A hn) :=
    RelayChain.Obstructions.admissible_of_embedding sub (admissible matchA cycles)
  apply (ecological_iff_common A).mp
  apply (ecological_iff_of_admissible hn ha).mpr
  apply (qualitative_relabel_iff σ A).mp
  exact ((ecological_iff_common _).mpr permanent).1

theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,matchA⟩ := member
  have cycles := checked.2.2 k hk
  apply transport matchA cycles
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hk
  exact canonical t _ matchA

end Maths.SixSpeciesClassification.InitialCertificateRows
