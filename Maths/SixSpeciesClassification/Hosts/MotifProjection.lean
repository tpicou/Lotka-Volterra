import Maths.SixSpeciesClassification.Hosts.MotifCertificate
import Maths.SixSpeciesClassification.Hosts.SupportChartHosts
import Maths.LotkaVolterraObstructions.LogisticLimit

/-! Removing the independent logistic coordinate gives failure on the original five species. -/
namespace MotifHosts
open RelayHosts SupportCharts Maths.Counterexample Maths.SixSpeciesClassification Filter Topology
noncomputable section
variable (F : Packet) (ok : F.Checks (motifRow F))

def coreMatrix (i j : Fin 5) : ℝ := F.A i.castSucc j.castSucc
def coreRates (i : Fin 5) : ℝ := F.r i.castSucc

include ok

private theorem core_growth (z : State) (i : Fin 5) :
    perCapita F.A F.r z i.castSucc =
      Maths.LotkaVolterra.growth (coreMatrix F) (coreRates F) (fun j : Fin 5 => z j.castSucc) i := by
  simp [perCapita, Maths.LotkaVolterra.growth, coreMatrix, coreRates, Fin.sum_univ_castSucc,
    Packet.A, (ok.catalogueRow.2.2.2.1 i).1, Fin.last]

private theorem last_growth (z : State) : perCapita F.A F.r z 5 = 1 - z 5 := by
  rw [perCapita, Fin.sum_univ_castSucc]
  have zero (i : Fin 5) : F.A 5 i.castSucc = 0 := by
    simp [Packet.A, (ok.catalogueRow.2.2.2.1 i).2]
  have diag : F.A 5 5 = -1 := by simp [Packet.A, ok.catalogueRow.2.2.2.2.1]
  simp [zero, diag, Packet.r, ok.catalogueRow.2.2.2.2.2, sub_eq_add_neg, Fin.last]

theorem positive_equilibrium :
    (∀ i, 0 < F.face 63 i) ∧ ∀ i, perCapita F.A F.r (F.face 63) i = 0 :=
  ⟨fun i => Rat.cast_pos.mpr (ok.equilibrium i).1, fun i => by
    rw [face_rates, (ok.equilibrium i).2, Rat.cast_zero]⟩

/-- All six-species positive solutions project to the core, and the independent
last population converges to one. Thus permanence of the core would give
permanence of the concrete six-species product. -/
private theorem product_permanent (hc : Maths.LotkaVolterra.Permanent (coreMatrix F) (coreRates F)) :
    Maths.LotkaVolterra.Permanent F.A F.r := by
  constructor
  · intro z hz
    obtain ⟨x,h0,hx,_⟩ := ProfileAFlowExistence.exists_ranked_solution F.A F.r z F.rank
      (F.witness ok).ranked (F.witness ok).diagonal (fun i => (hz i).le)
    exact ⟨x,h0,hx,DissipativeBounds.solution_positive _ _ _ hx (h0 ▸ hz)⟩
  obtain ⟨lo,hi,hlo,hlt,box⟩ := hc.2
  refine ⟨min lo (1/2), max hi 2, lt_min hlo (by norm_num),
    (min_le_left _ _).trans_lt (hlt.trans_le (le_max_left _ _)), ?_⟩
  intro x x0 sol
  let y := fun t => x t (5 : Fin 6)
  have pos := DissipativeBounds.solution_positive F.A F.r x sol x0
  have limit : Tendsto y atTop (𝓝 1) := by
    apply RelayChain.logistic_tendsto (a := fun _ => 1) zero_lt_one
      (fun t ht => pos t ht 5) tendsto_const_nhds
    intro t ht
    change HasDerivAt _ (x t 5 * (1 - x t 5)) t
    rw [← last_growth F ok (x t)]
    exact sol t ht 5
  have small := limit.eventually (lt_mem_nhds (show (1/2 : ℝ) < 1 by norm_num))
  have large := limit.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))
  have coreSol : Maths.LotkaVolterra.Solution (coreMatrix F) (coreRates F)
      (fun t (j : Fin 5) => x t j.castSucc) := by
    intro t ht i
    change HasDerivAt _ (x t i.castSucc * _) t
    rw [← core_growth F ok (x t) i]
    exact sol t ht i.castSucc
  filter_upwards [box _ (fun j => x0 j.castSucc) coreSol, small, large] with t hcore hlow hhigh i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact ⟨(min_le_right _ _).trans hlow.le, hhigh.le.trans (le_max_right _ _)⟩
  · exact ⟨(min_le_left _ _).trans (hcore j).1, (hcore j).2.trans (le_max_left _ _)⟩

theorem core_nonpermanent : ¬ Maths.LotkaVolterra.Permanent (coreMatrix F) (coreRates F) := by
  obtain ⟨s,hs⟩ := (SupportCharts.perturbed_failure (F.witness ok) (F.face 63) (fun _ _ => 0)).exists
  apply mt (product_permanent F ok)
  change ¬ Maths.LotkaVolterra.Permanent (PerturbedBox.matrix F.A (fun _ _ => 0) s)
    (PerturbedBox.intrinsicAt F.r (F.face 63) (fun _ _ => 0) s) at hs
  have mat : PerturbedBox.matrix F.A (fun _ _ => 0) s = F.A := by
    funext i j
    simp [PerturbedBox.matrix]
  have rates : PerturbedBox.intrinsicAt F.r (F.face 63) (fun _ _ => 0) s = F.r := by
    funext i
    simp [PerturbedBox.intrinsicAt]
  rwa [mat,rates] at hs

theorem original_failure :
    ¬ Maths.LotkaVolterra.QualitativelyPermanent (fun i j : Fin 5 => (F.seed.integerEntry i j : ℝ)) := by
  intro hp
  apply core_nonpermanent F ok
  apply hp
  · intro i j
    change ((F.interaction i.castSucc j.castSucc : ℝ) < 0 ↔ (F.seed.integerEntry i j : ℝ) < 0) ∧
      (0 < (F.interaction i.castSucc j.castSucc : ℝ) ↔ 0 < (F.seed.integerEntry i j : ℝ))
    exact_mod_cast ok.catalogueRow.2.2.1 i.castSucc j.castSucc
  · refine ⟨fun i : Fin 5 => F.face 63 i.castSucc, fun i => (positive_equilibrium F ok).1 _, fun i => ?_⟩
    rw [← core_growth F ok (F.face 63) i]
    exact (positive_equilibrium F ok).2 _
end
end MotifHosts
