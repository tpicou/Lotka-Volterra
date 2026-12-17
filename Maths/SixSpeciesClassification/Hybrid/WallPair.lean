import Maths.SixSpeciesClassification.Hybrid.WallPairKeys
import Maths.SixSpeciesClassification.Hybrid.Wall1201Permanent
import Maths.SixSpeciesClassification.Hybrid.Wall421Permanent

/-! End-to-end statements for the 23 first assignments and their two further matches. -/
namespace Maths.SixSpeciesClassification.Hybrid.WallPair
open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open Coverage.Points (Key)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

theorem resolved : Coverage.Extra.Resolves keys := by
  intro k hk
  rcases List.mem_append.mp hk with h | h
  · exact Wall1201.resolved k h
  · exact Wall421.resolved k h

theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,signs⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved k hk _ signs)

theorem twenty_five :
    keys.length = 25 ∧ keys.Nodup ∧
    (∀ k ∈ keys, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    (∀ (B : Interaction) (k : Key), k ∈ keys → ∀ l ∈ keys,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l) ∧
    ∀ A : Interaction, (∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) →
      Maths.LotkaVolterra.QualitativelyPermanent A :=
  ⟨checked.1,checked.2,distinct_orbits.2.2.1,
    distinct_orbits.2.2.2,end_to_end⟩

theorem twenty_three :
    original.length = 23 ∧ original.Nodup ∧
    (∀ k ∈ original, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    (∀ (B : Interaction) (k : Key), k ∈ original → ∀ l ∈ original,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l) ∧
    ∀ A : Interaction, (∃ k ∈ original, ∃ σ, Realizes k.1 k.2 (relabel σ A)) →
      Maths.LotkaVolterra.QualitativelyPermanent A := by
  refine ⟨named.1,named.2.1,fun k h => distinct_orbits.2.2.1 k (included k h),
    fun B k hk l hl => orbit_unique B k (included k hk) l (included l hl),?_⟩
  rintro A ⟨k,h,σ,r⟩
  exact end_to_end A ⟨k,included k h,σ,r⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``resolved, ``end_to_end, ``twenty_five, ``twenty_three] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.WallPair
