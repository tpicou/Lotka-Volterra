import Maths.SixSpeciesClassification.Hosts.C1Window
import Maths.SixSpeciesClassification.Hosts.C1HostTheorems

namespace C1Hosts
open Maths.Counterexample Maths.SixSpeciesClassification MotifHosts RelayHosts Filter Topology Set
open RelayChain.Obstructions (Admissible Embeds)
noncomputable section

/-- Use the same filling on every return. The bounded ratio and the compact
five-species strip jointly give a repeatable negative weighted-growth window. -/
theorem family_nonpermanent (H : Interaction) : ∀ᶠ s in 𝓝[>] (0:ℝ),
    ¬ Maths.LotkaVolterra.Permanent (matrix H s) (rates H s) := by
  obtain ⟨W⟩ := exists_window H
  filter_upwards [W.step,tracking_strip H W.M W.m W.δ W.hm W.hδ] with s step bar
  obtain ⟨B,sync,thin,preserve⟩ := bar
  let N := {z : State | z ∈ B ∧ z ∈ cube W.M ∧ Rich W.m z ∧
    ∃ y ∈ W.K, ∃ d : ℝ, project z d = y.val}
  refine ContractingWindows.not_permanent physicalWeights N ?_ W.hT
    (show -(1/2:ℝ)*W.T < 0 from mul_neg_of_neg_of_pos (by norm_num) W.hT) ?_
  · obtain ⟨y,hy,hp,box,rich⟩ := W.start
    have pos (i) : 0 < diagonalLift y.val i := hp _
    have rat : logRatio (diagonalLift y.val) = 0 := by change Real.log (y.val 3)-Real.log (y.val 3)=0; ring
    exact ⟨diagonalLift y.val,⟨sync _ box rich pos rat,box,rich,y,hy,y.val 5,projection_lift _⟩,pos⟩
  · intro x sol init pos
    obtain ⟨bar,box,rich,y,hy,d,match'⟩ := init
    have ratio := thin (x 0) box rich pos bar
    obtain ⟨stay,ret,neg⟩ := step y hy (logRatio (x 0)) ratio x sol (by
      rw [← match',recover _ pos])
    have endB := preserve x sol pos bar W.T W.hT.le stay
    exact ⟨⟨endB,(stay W.T ⟨W.hT.le,le_rfl⟩).1,(stay W.T ⟨W.hT.le,le_rfl⟩).2,ret⟩,neg⟩

/-- Every admissible six-species host containing C1 fails the common strong
definition of qualitative permanence, with arbitrary signs on the extra edges. -/
theorem c1_host_failure {H : Interaction} (hn : ∀ i, H i i < 0)
    (ha : Admissible (graph H hn)) (copy : Embeds c1.graph (graph H hn)) :
    ¬ Maths.LotkaVolterra.QualitativelyPermanent H := by
  obtain ⟨σ,realizations⟩ := matched_host_realizations hn copy
  let J := relabel σ H
  have neg (i) : J i i < 0 := hn (σ i)
  have sub : Embeds (graph J neg) (graph H hn) := ⟨σ.toEmbedding,fun _ _ _ => ⟨id,id⟩⟩
  have adm : Admissible (graph J neg) := RelayChain.Obstructions.admissible_of_embedding sub ha
  obtain ⟨s,⟨signs,eq,_⟩,bad⟩ := (realizations.and (family_nonpermanent J)).exists
  intro hp
  have hj := (qualitative_relabel_iff σ H).mpr (qualitative_of_common hp)
  have eco := (ecological_iff_of_admissible neg adm).mpr hj
  exact bad ⟨eco.2 _ signs _ eq,(permanent_iff_eventual_box _ _).mp (hj _ signs _ eq)⟩

/-- Physical species 2 acts positively on species 1, with every other sign
taken from C1. Matrix indices here are zero based and the recipient is the row. -/
def singleEdge21 : Interaction := fun i j => if i=0 ∧ j=1 then 1 else A i j

theorem singleEdge21_failure : ¬ Maths.LotkaVolterra.QualitativelyPermanent singleEdge21 := by
  have keep (i j) : (A i j < 0 → singleEdge21 i j < 0) ∧ (0 < A i j → 0 < singleEdge21 i j) := by
    by_cases e : i=0 ∧ j=1
    · obtain ⟨rfl,rfl⟩ := e
      have zero : A 0 1 = 0 := by unfold A; exact_mod_cast (show baseQ 0 1=0 by decide +kernel)
      simp [zero]
    · simp [singleEdge21,e]
  obtain ⟨s,signs,eq,bad⟩ := ((host_signs singleEdge21 keep).and
    (((interior_equilibrium singleEdge21).filter_mono nhdsWithin_le_nhds).and (family_nonpermanent singleEdge21))).exists
  exact fun hp => bad (hp _ signs _ eq)

#print axioms c1_host_failure
#print axioms singleEdge21_failure
end
end C1Hosts
