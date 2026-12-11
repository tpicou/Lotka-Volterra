import Maths.SixSpeciesClassification.Hosts.C1Synchronous

namespace C1Hosts
open Maths.Counterexample Maths.SixSpeciesClassification MotifHosts RelayHosts Filter Topology
open Clone.M4 (projection)
noncomputable section

def productA (H : Interaction) (s : ℝ) :=
  PerturbedBox.matrix parent.A (padded (quotientDirection H)) s

def productR (H : Interaction) (s : ℝ) :=
  PerturbedBox.intrinsicAt parent.r (parent.face 63) (padded (quotientDirection H)) s

theorem core_entries (H : Interaction) (s : ℝ) (i j : Fin 5) :
    productA H s i.castSucc j.castSucc = core H s i j := by
  simp [productA,core,coreMatrix,PerturbedBox.matrix,padded]

theorem product_edges (H : Interaction) (s : ℝ) :
    (∀ j : Fin 5, productA H s 5 j.castSucc = 0 ∧ productA H s j.castSucc 5 = 0) ∧
    productA H s 5 5 = -1 ∧ productR H s 5 = 1 := by
  have z := MotifRow4.checked.catalogueRow.2.2.2
  have row (j : Fin 6) : padded (quotientDirection H) (Fin.last 5) j = 0 := by
    simp only [padded,Fin.lastCases_last]
  have col (j : Fin 5) : padded (quotientDirection H) j.castSucc (Fin.last 5) = 0 := by
    simp only [padded,Fin.lastCases_castSucc,Fin.lastCases_last]
  change ∀ j, padded (quotientDirection H) 5 j = 0 at row
  change ∀ j : Fin 5, padded (quotientDirection H) j.castSucc 5 = 0 at col
  constructor
  · intro j
    simp [productA,PerturbedBox.matrix,row,col,Packet.A,z.1 j]
  · simp [productA,productR,PerturbedBox.matrix,PerturbedBox.intrinsicAt,row,Packet.A,
      Packet.r,z.2.1,z.2.2]

/-- A positive edge of the quotient has a positive source in the corresponding
block for every physical recipient. The minimum rank in each fiber ranks the quotient. -/
private theorem core_rank (H : Interaction) (s : ℝ) (agree : compatible H)
    (signs : Maths.LotkaVolterra.SameSigns (PerturbedBox.matrix A (syncDirection H) s) H)
    (rank : Fin 6 → ℕ) (hr : DissipativeBounds.PositiveRanked H rank) :
    ∃ v : Fin 5 → ℕ, ∀ i j, i ≠ j → 0 < core H s i j → v j < v i := by
  classical
  have ex (i : Fin 5) : ∃ n : ℕ, ∃ a, projection a = i ∧ rank a = n := by
    obtain ⟨a,ha⟩ := Clone.M4.realization.1 i
    exact ⟨rank a,a,ha,rfl⟩
  refine ⟨fun i => Nat.find (ex i),?_⟩
  intro i j ne edge
  obtain ⟨a,ha,ra⟩ := Nat.find_spec (ex i)
  rw [← ha,← sync_block H agree] at edge
  obtain ⟨b,eq,hb⟩ : ∃ b, projection b = j ∧ 0 < PerturbedBox.matrix A (syncDirection H) s a b := by
    by_contra! none
    apply edge.not_ge
    apply Finset.sum_nonpos
    intro b _
    split_ifs with h
    · simpa using none b h
    · exact le_rfl
  have ab : a ≠ b := fun h => ne ((ha.symm.trans (congrArg projection h)).trans eq)
  exact (Nat.find_min' (ex j) ⟨b,eq,rfl⟩).trans_lt ((hr a b ab.symm ((signs a b).2.mp hb)).trans_eq ra)

theorem product_exists (H : Interaction) (s : ℝ) (agree : compatible H)
    (signs : Maths.LotkaVolterra.SameSigns (PerturbedBox.matrix A (syncDirection H) s) H)
    (hn : ∀ i, H i i < 0) (ha : RelayChain.Obstructions.Admissible (graph H hn))
    (diag : ∀ i, core H s i i < 0) :
    ∀ z : State, (∀ i, 0 < z i) → ∃ x, x 0 = z ∧ Solution (productA H s) (productR H s) x ∧
      ∀ t ≥ 0, ∀ i, 0 < x t i := by
  obtain ⟨rank,hr⟩ := positive_rank_of_admissible hn ha
  obtain ⟨v,hv⟩ := core_rank H s agree signs rank hr
  let v6 : Fin 6 → ℕ := Fin.lastCases 0 v
  have edges := product_edges H s
  have ranked : DissipativeBounds.PositiveRanked (productA H s) v6 := by
    intro i
    refine Fin.lastCases ?_ (fun a => ?_) i
    · intro j
      refine Fin.lastCases (by simp) (fun b => ?_) j
      simp [show Fin.last 5 = (5 : Fin 6) from rfl,(edges.1 b).1]
    · intro j
      refine Fin.lastCases ?_ (fun b => ?_) j
      · simp [show Fin.last 5 = (5 : Fin 6) from rfl,(edges.1 a).2]
      · simpa [v6,core_entries,ne_comm] using hv a b
  have negative (i : Fin 6) : productA H s i i < 0 := by
    refine Fin.lastCases ?_ (fun a => ?_) i
    · rw [show Fin.last 5 = (5 : Fin 6) from rfl,edges.2.1]; norm_num
    · simpa [core_entries] using diag a
  intro z hz
  obtain ⟨x,h0,hx,_⟩ := ProfileAFlowExistence.exists_ranked_solution _ _ z v6 ranked negative
    (fun i => (hz i).le)
  exact ⟨x,h0,hx,DissipativeBounds.solution_positive _ _ _ hx (h0 ▸ hz)⟩

end
end C1Hosts
