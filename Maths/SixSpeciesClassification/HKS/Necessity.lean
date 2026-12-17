import Maths.SixSpeciesClassification.HKS.OddCycles
import Maths.SixSpeciesClassification.HKS.Common

/-! Necessity of the simple-cycle test for all six-species realizations.
The ten calculated examples are used here as seeds under arbitrary fillings.
The host need not satisfy any other graph condition. -/

namespace Maths.SixSpeciesClassification.HKS
open Maths.Counterexample
open CycleHosts (coefficients)
open RelayChain.Obstructions (Admissible)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
/-- Read the actual rational matrices. Every nonzero off-diagonal entry
is a letter of the advertised word in recipient-row convention. -/
theorem packet_edges :
    ∀ (t : OddCycle) (d : Fin 6), t.word.length = d.val+1 →
      ∀ i j, i ≠ j → t.packet.A i j ≠ 0 →
      ∃ a : Fin (d.val+1),
        i = Fin.castLE (Nat.succ_le_of_lt d.isLt) (finRotate _ a) ∧
        j = Fin.castLE (Nat.succ_le_of_lt d.isLt) a ∧
        (t.packet.A i j < 0 → t.word[a.val]? = some false) ∧
        (0 < t.packet.A i j → t.word[a.val]? = some true) := by
  decide +kernel

/-- Match a failed test to a packet, preserving both signs, even when
the violating cycle uses only a proper subset of the host vertices. -/
theorem odd_cycle_located (A : Interaction) (hn : ∀ i, A i i < 0)
    (bad : ¬ Admissible (graph A hn))
    (nonpos : ∀ (d : ℕ) (v : Fin (d+1) ↪ Fin 6), (∀ i, v i ≠ v (finRotate _ i)) →
      (∏ i, A (v (finRotate _ i)) (v i)) ≤ 0) :
    ∃ (σ : Equiv.Perm (Fin 6)) (t : OddCycle), ∀ i j,
      (coefficients t.packet i j < 0 → relabel σ A i j < 0) ∧
      (0 < coefficients t.packet i j → 0 < relabel σ A i j) := by
  obtain ⟨d,w,len,prod,many,align⟩ := locate_bad_cycle A hn bad nonpos
  obtain ⟨k,t,size,letters⟩ := rotate_word d w len prod many
  obtain ⟨σ,hσ⟩ := align k
  refine ⟨σ,t,fun i j => ?_⟩
  change ((t.packet.A i j : ℝ) < 0 → _) ∧ (0 < (t.packet.A i j : ℝ) → _)
  rw [Rat.cast_lt_zero, Rat.cast_pos]
  by_cases h : i = j
  · subst j
    exact ⟨fun _ => hn (σ i),fun pos => False.elim (((data t).1 i).not_gt pos)⟩
  by_cases z : t.packet.A i j = 0
  · simp [z]
  obtain ⟨a,rfl,rfl,neg,pos⟩ := packet_edges t d size i j h z
  exact ⟨fun n => (hσ a).1 (Option.some.inj ((letters a).symm.trans (neg n))),
    fun p => (hσ a).2 (Option.some.inj ((letters a).symm.trans (pos p)))⟩

/-- The HKS cycle condition follows from qualitative permanence, including
global forward existence, without a citation as a proof argument. -/
theorem cycle_necessity : HKSCycleNecessity := by
  intro A hn hp
  by_contra bad
  obtain ⟨σ,t,keep⟩ := odd_cycle_located A hn bad (fun _ v distinct =>
    cycle_product_nonpos_of_qualitative hn (qualitative_of_common hp) v distinct)
  exact odd_cycle_failure t (relabel σ A) keep ((common_relabel_iff σ A).mpr hp)

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``rotate_word, ``packet_edges, ``odd_perturbed_failure, ``odd_cycle_failure,
      ``odd_cycle_located, ``cycle_necessity] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.HKS
