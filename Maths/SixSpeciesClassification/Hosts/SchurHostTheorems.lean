import Maths.SixSpeciesClassification.Hosts.SchurHostDynamics
import Maths.Counterexample.Permanence

/-! Signed host implications for the two entries in the locked catalogue. -/
namespace SchurHosts
open Maths.Counterexample Maths.SixSpeciesClassification
open SchurCycle SchurTube SchurNonpermanence PerturbedBox Set Filter Topology
open RelayChain.Obstructions (Embeds Admissible)
noncomputable section

private theorem diag (e : ℝ) (i : Fin 6) : (six e).A i i < 0 := by
  fin_cases i <;> norm_num [six]

private theorem aligned_failure {e : ℝ} (he : e = 1 ∨ e = -1) (H : Interaction)
    (keep : ∀ i j, ((six e).A i j < 0 → H i j < 0) ∧ (0 < (six e).A i j → 0 < H i j)) :
    ¬ Maths.LotkaVolterra.QualitativelyPermanent H := by
  let A := scaledA e
  let D := fun i j => if A i j = 0 then H i j else 0
  have near := (perturbed_failure he D).filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  obtain ⟨s,bad,hs⟩ := (near.and (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
  have retained (i j) : (A i j < 0 → H i j < 0) ∧ (0 < A i j → 0 < H i j) := by
    have pos : 0 < speed i := by fin_cases i <;> norm_num [speed]
    exact ⟨fun h => (keep i j).1 (neg_of_mul_neg_right h pos.le),
      fun h => (keep i j).2 ((mul_pos_iff_of_pos_left pos).mp h)⟩
  intro h
  apply bad (h _ _ _ ⟨equilibrium e,(equilibrium_spec he).1,?_⟩)
  · intro i j
    change (matrix A D s i j < 0 ↔ H i j < 0) ∧ (0 < matrix A D s i j ↔ 0 < H i j)
    rcases lt_trichotomy (A i j) 0 with hn | hz | hp
    · simp [PerturbedBox.matrix,D,hn.ne,hn,(retained i j).1 hn,not_lt_of_gt hn,not_lt_of_gt ((retained i j).1 hn)]
    · simp [PerturbedBox.matrix,D,hz,mul_neg_iff,hs,hs.not_gt]
    · simp [PerturbedBox.matrix,D,hp.ne',hp,(retained i j).2 hp,not_lt_of_gt hp,not_lt_of_gt ((retained i j).2 hp)]
  · intro i
    change rate (scaledA e) D (scaledR e) (equilibrium e) s (equilibrium e) i = 0
    simp [rate_eq,(equilibrium_spec he).2]

private theorem embedded_failure {e : ℝ} (he : e = 1 ∨ e = -1) {H : Interaction}
    (hn : ∀ i, H i i < 0) (admissible : Admissible (graph H hn))
    (copy : Embeds (graph (six e).A (diag e)) (graph H hn)) :
    ¬ Maths.LotkaVolterra.QualitativelyPermanent H := by
  obtain ⟨f,pres⟩ := copy
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective f ⟨f.injective,Finite.surjective_of_injective f.injective⟩
  let J := relabel σ H
  have neg (i : Fin 6) : J i i < 0 := hn (σ i)
  have sub : Embeds (graph J neg) (graph H hn) := ⟨σ.toEmbedding,fun _ _ _ => ⟨id,id⟩⟩
  have adm : Admissible (graph J neg) := RelayChain.Obstructions.admissible_of_embedding sub admissible
  have keep (i j : Fin 6) : ((six e).A i j < 0 → J i j < 0) ∧ (0 < (six e).A i j → 0 < J i j) := by
    by_cases hij : i = j
    · subst j
      exact ⟨fun _ => neg i,fun h => False.elim ((diag e i).not_gt h)⟩
    exact ⟨(pres i j hij).2,(pres i j hij).1⟩
  intro h
  apply aligned_failure he J keep
  have hj := (qualitative_relabel_iff σ H).mpr (qualitative_of_common h)
  have eco := (ecological_iff_of_admissible neg adm).mpr hj
  intro B signs r eq
  exact ⟨eco.2 B signs r eq,(permanent_iff_eventual_box B r).mp (hj B signs r eq)⟩

def T1seed : Seed := catalogue[43]'(by decide +kernel)
def T2seed : Seed := catalogue[44]'(by decide +kernel)

theorem catalogue_names : T1seed.name = "T1".toList ∧ T2seed.name = "T2".toList := by decide +kernel

private theorem model_copy (s : Seed) (size : s.rows.length = 6) (e : ℤ)
    (signs : ∀ i j : Fin 6, (0 < (six (e:ℚ)).A i j → 0 < s.integerEntry i j) ∧
      ((six (e:ℚ)).A i j < 0 → s.integerEntry i j < 0)) :
    Embeds (graph (six (e:ℝ)).A (diag e)) s.graph := by
  let f := (finCongr size.symm).toEmbedding
  refine ⟨f,fun (i j : Fin 6) _ => ?_⟩
  change (0 < (six (e:ℝ)).A i j → 0 < s.graph.matrix (f i) (f j)) ∧
    ((six (e:ℝ)).A i j < 0 → s.graph.matrix (f i) (f j) < 0)
  have code : ((six (e:ℚ)).A i j : ℝ) = (six (e:ℝ)).A i j := by
    fin_cases i <;> fin_cases j <;> norm_num [six]
  rw [matrix_eq_code,← code]
  change (0 < ((six (e:ℚ)).A i j : ℝ) → 0 < (s.integerEntry i j : ℝ)) ∧
    (((six (e:ℚ)).A i j : ℝ) < 0 → (s.integerEntry i j : ℝ) < 0)
  exact_mod_cast signs i j

theorem T1_host_failure {H : Interaction} (hn : ∀ i, H i i < 0)
    (ha : Admissible (graph H hn)) (copy : Embeds T1seed.graph (graph H hn)) :
    ¬ Maths.LotkaVolterra.QualitativelyPermanent H := by
  apply embedded_failure (e:=1) (Or.inl rfl) hn ha
  exact embeds_trans (by simpa using model_copy T1seed rfl 1 (by decide +kernel)) copy

theorem T2_host_failure {H : Interaction} (hn : ∀ i, H i i < 0)
    (ha : Admissible (graph H hn)) (copy : Embeds T2seed.graph (graph H hn)) :
    ¬ Maths.LotkaVolterra.QualitativelyPermanent H := by
  apply embedded_failure (e:=-1) (Or.inr rfl) hn ha
  exact embeds_trans (by simpa using model_copy T2seed rfl (-1) (by decide +kernel)) copy

/-- Every admissible six-species host of either signed catalogue entry admits
a realization with a positive equilibrium that fails ecological permanence. -/
theorem T1_or_T2_host_failure {H : Interaction} (hn : ∀ i, H i i < 0)
    (ha : Admissible (graph H hn))
    (copy : Embeds T1seed.graph (graph H hn) ∨ Embeds T2seed.graph (graph H hn)) :
    ¬ Maths.LotkaVolterra.QualitativelyPermanent H :=
  copy.elim (T1_host_failure hn ha) (T2_host_failure hn ha)

#print axioms robust_tube
#print axioms perturbed_failure
#print axioms catalogue_names
#print axioms T1_host_failure
#print axioms T2_host_failure
#print axioms T1_or_T2_host_failure
end
end SchurHosts
