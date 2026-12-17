import Maths.SixSpeciesClassification.Hosts.MotifProjection
import Maths.SixSpeciesClassification.Hosts.MotifRow4
import Maths.SixSpeciesClassification.Clone

/-! The concrete M4 counter-realization lifts to the exact C1 pattern. -/
namespace MotifHosts
open Maths.Counterexample Maths.SixSpeciesClassification SupportCharts RelayHosts Filter
open Clone.M4 (projection)
noncomputable section

abbrev c1 := catalogue[47]'(by decide +kernel)

private abbrev parent := MotifRow4.data
private def cloneMatrixQ (i j : Fin 6) : ℚ :=
  (![100000, 2000000000, 10000000, 10000, 5000000] (projection i) : ℚ) * Clone.M4.full i j
private def cloneMatrix (i j : Fin 6) : ℝ := cloneMatrixQ i j
private def cloneRates (i : Fin 6) := coreRates parent (projection i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem c1_catalogue :
    c1.name = "C1".toList ∧ c1 ∈ catalogue ∧ c1.rows.length = 6 ∧
    ∀ i j : Fin 6, (cloneMatrixQ i j < 0 ↔ c1.integerEntry i j < 0) ∧
      (0 < cloneMatrixQ i j ↔ 0 < c1.integerEntry i j) := by decide +kernel

set_option maxRecDepth 65536 in
private theorem blockQ : ∀ (i : Fin 6) (k : Fin 5),
    Clone.weightedBlock projection (fun _ => 1) cloneMatrixQ i k =
      (parent.interaction (projection i).castSucc k.castSucc : ℚ) := by decide +kernel

private theorem block (i : Fin 6) (k : Fin 5) :
    Clone.weightedBlock projection (fun _ => 1) cloneMatrix i k = coreMatrix parent (projection i) k := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) (blockQ i k)
  simpa [Clone.weightedBlock, cloneMatrix, coreMatrix, Packet.A, Rat.cast_sum, apply_ite] using h

/-- Existence on the original five-dimensional system follows by projecting the
global positive solution of the product from any extension of the initial state. -/
private theorem core_exists (z : Fin 5 → ℝ) (hz : ∀ j, 0 < z j) :
    ∃ x, x 0 = z ∧ Maths.LotkaVolterra.Solution (coreMatrix parent) (coreRates parent) x ∧
      ∀ t ≥ 0, ∀ i, 0 < x t i := by
  let initial : State := Fin.lastCases 1 z
  have pos (i : Fin 6) : 0 < initial i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change (0 : ℝ) < Fin.lastCases (motive := fun _ => ℝ) 1 z (Fin.last 5)
      rw [Fin.lastCases_last]
      norm_num
    · simpa [initial] using hz j
  let F := parent.witness MotifRow4.checked
  obtain ⟨x,h0,hx,_⟩ := ProfileAFlowExistence.exists_ranked_solution parent.A parent.r initial parent.rank
    F.ranked F.diagonal (fun i => (pos i).le)
  have hp := DissipativeBounds.solution_positive _ _ _ hx (h0 ▸ pos)
  refine ⟨fun t (i : Fin 5) => x t i.castSucc, ?_, ?_, fun t ht i => hp t ht i.castSucc⟩
  · funext i
    simp [h0,initial]
  · intro t ht i
    have zero : parent.A i.castSucc 5 = 0 := by
      simp [Packet.A,(MotifRow4.checked.catalogueRow.2.2.2.1 i).1]
    have gr : perCapita parent.A parent.r (x t) i.castSucc =
        Maths.LotkaVolterra.growth (coreMatrix parent) (coreRates parent) (fun j : Fin 5 => x t j.castSucc) i := by
      rw [perCapita, Fin.sum_univ_castSucc]
      simp [zero, Fin.last, coreMatrix, coreRates, Maths.LotkaVolterra.growth]
    change HasDerivAt _ (x t i.castSucc * _) t
    rw [← gr]
    exact hx t ht i.castSucc

theorem c1_seed_failure :
    ¬ Maths.LotkaVolterra.QualitativelyPermanent (fun i j : Fin 6 => (c1.integerEntry i j : ℝ)) := by
  intro h
  let q : Fin 5 → ℝ := fun i => parent.face 63 i.castSucc
  have eq (i : Fin 5) : 0 < q i ∧ Clone.growth (coreMatrix parent) (coreRates parent) q i = 0 := by
    obtain ⟨pos,zero⟩ := positive_equilibrium parent MotifRow4.checked
    refine ⟨pos _,?_⟩
    have hz := zero i.castSucc
    rw [perCapita, Fin.sum_univ_castSucc] at hz
    have absent : parent.A i.castSucc 5 = 0 := by
      simp [Packet.A,(MotifRow4.checked.catalogueRow.2.2.2.1 i).1]
    simpa [q,coreMatrix,coreRates,Clone.growth,Fin.last,absent] using hz
  have lifted := Clone.equilibrium_lift projection (fun _ => 1) cloneRates (coreRates parent) q
    cloneMatrix (coreMatrix parent) (fun _ => zero_lt_one) (fun _ => rfl) block eq
  have signs : Maths.LotkaVolterra.SameSigns cloneMatrix (fun i j : Fin 6 => (c1.integerEntry i j : ℝ)) := by
    intro i j
    change ((cloneMatrixQ i j : ℝ) < 0 ↔ (c1.integerEntry i j : ℝ) < 0) ∧
      (0 < (cloneMatrixQ i j : ℝ) ↔ 0 < (c1.integerEntry i j : ℝ))
    exact_mod_cast c1_catalogue.2.2.2 i j
  have full := h cloneMatrix signs cloneRates ⟨_,fun i => (lifted i).1,fun i => (lifted i).2⟩
  apply core_nonpermanent parent MotifRow4.checked
  refine ⟨core_exists,?_⟩
  obtain ⟨lo,hi,hl,hlt,bounds⟩ := full.2
  refine ⟨lo,hi,hl,hlt,?_⟩
  intro y y0 sol
  have liftedSol := Clone.solution_lift projection (fun _ => 1) cloneRates (coreRates parent)
    cloneMatrix (coreMatrix parent) (fun _ => rfl) block sol
  have box := bounds _ (fun i => by simpa [Clone.lift] using y0 (projection i)) liftedSol
  filter_upwards [box] with t ht j
  obtain ⟨i,rfl⟩ := Clone.M4.realization.1 j
  simpa [Clone.lift] using ht i

#print axioms c1_seed_failure
end
end MotifHosts
