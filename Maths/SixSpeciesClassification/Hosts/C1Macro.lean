import Maths.SixSpeciesClassification.Hosts.C1Synchronous
import Maths.SixSpeciesClassification.Hosts.SupportChartReturn
import Maths.SixSpeciesClassification.Hosts.C1Gate
import Maths.SixSpeciesClassification.Hosts.C1PassageBounds

namespace C1Hosts
open Maths.Counterexample Maths.SixSpeciesClassification Set Filter Topology MotifHosts RelayHosts SupportCharts
open Clone.M4 (projection)

noncomputable section

abbrev modelData := parent.witness MotifRow4.checked

def diagonalLift (z : State) : State := fun i => z (projection i).castSucc

def inflate (u : ℝ) (z : State) : State := fun i =>
  if i=3 then Real.exp u * z 3 else diagonalLift z i

def project (z : State) (d : ℝ) : State := Fin.lastCases d (fun i => z (pick i))

theorem inflate_zero (z : State) : inflate 0 z = diagonalLift z := by
  funext i
  by_cases h : i=3
  · subst i; simp [inflate,diagonalLift,projection]
  · simp [inflate,h]

theorem recover (z : State) (pos : ∀ i, 0 < z i) (d : ℝ) :
    inflate (logRatio z) (project z d) = z := by
  have eq : Real.exp (logRatio z)* z 0 = z 3 := by
    rw [logRatio,Real.exp_sub,Real.exp_log (pos 3),Real.exp_log (pos 0),div_mul_cancel₀ _ (pos 0).ne']
  funext i
  fin_cases i <;> first | rfl | exact eq

theorem inflate_cont : Continuous (fun p : ℝ × State => inflate p.1 p.2) := by
  apply continuous_pi; intro i
  by_cases h : i=3 <;> simp [inflate,h,diagonalLift] <;> fun_prop

theorem project_cont : Continuous (fun p : State × ℝ => project p.1 p.2) := by
  apply continuous_pi; intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact continuous_snd
  · simp only [project,Fin.lastCases_castSucc]; fun_prop

theorem projection_lift (z : State) : project (diagonalLift z) (z 5) = z := by
  funext i; fin_cases i <;> rfl

theorem growth_diagonal (z : State) (i : Fin 6) :
    perCapita A r (diagonalLift z) i = perCapita parent.A parent.r z (projection i).castSucc := by
  let y := fun j : Fin 5 => z j.castSucc
  have h := Clone.growth_lift projection (fun _ => 1) r (coreRates parent) y A (coreMatrix parent)
    (fun _ => rfl) base_block i
  have last (j : Fin 5) : parent.A j.castSucc (Fin.last 5) = 0 := by
    change (parent.interaction j.castSucc (Fin.last 5) : ℝ) = 0
    exact_mod_cast (MotifRow4.checked.catalogueRow.2.2.2.1 j).1
  calc
    _ = Clone.growth (coreMatrix parent) (coreRates parent) y (projection i) := by
      simpa only [Clone.growth,Clone.lift,one_mul,diagonalLift,perCapita,y] using h
    _ = _ := by rw [perCapita,Fin.sum_univ_castSucc,last,zero_mul,add_zero]; rfl

def physicalWeights (i : Fin 6) := if i=3 then 0 else parent.w (projection i).castSucc

theorem weighted_diagonal (z : State) :
    (∑ i, (physicalWeights i : ℝ)*perCapita A r (diagonalLift z) i) =
      ∑ i, (parent.w i : ℝ)*perCapita parent.A parent.r z i := by
  simp_rw [growth_diagonal]
  have last : parent.w 5 = 0 := rfl
  simp [Fin.sum_univ_succ,physicalWeights,projection,last]
  ring

def richness (z : State) := max (z 0) (min (z 1) (min (z 5) (z 2+z 4)))

theorem macro_rich {U : State} (y : Box U) (h : parent.layout.Rich (supp U y)) :
    0 < richness (diagonalLift y.val) := by
  obtain ⟨j,hj⟩ := h
  have get (i) (hi : i ∈ members (parent.layout.node j)) := (supp_mem y i).mp (hj hi)
  change 0 < max (y.val 3) (min (y.val 4) (min (y.val 2) (y.val 0+y.val 1)))
  have masks : ∀ j, 3 ∈ members (parent.layout.node j) ∨
      (4 ∈ members (parent.layout.node j) ∧ 2 ∈ members (parent.layout.node j) ∧
        (0 ∈ members (parent.layout.node j) ∨ 1 ∈ members (parent.layout.node j))) := by decide +kernel
  rcases masks j with hit|⟨h4,h2,h0|h1⟩
  · exact (get _ hit).trans_le (le_max_left ..)
  · exact (lt_min (get _ h4) (lt_min (get _ h2) (add_pos_of_pos_of_nonneg (get _ h0) (y.property.1 1)))).trans_le (le_max_right ..)
  · exact (lt_min (get _ h4) (lt_min (get _ h2) (add_pos_of_nonneg_of_pos (y.property.1 0) (get _ h1)))).trans_le (le_max_right ..)

theorem physical_cap (lower : State) :
    ∃ V : State, (∀ i, 0 < V i ∧ lower i ≤ V i) ∧
      ∀ z ∈ Icc 0 V, ∀ i, z i = V i → perCapita A r z i < 0 := by
  let rank := fun i => parent.rank (projection i).castSucc
  have qr : ∀ i j, j ≠ i → 0 < baseQ i j → rank j < rank i := by decide +kernel
  have qd : ∀ i, baseQ i i < 0 := by decide +kernel
  obtain ⟨V,v,cap⟩ := DissipativeBox.exists_inward_box A r lower rank
    (fun i j ne pos => qr i j ne (by unfold A at pos; exact_mod_cast pos))
    (fun i => by unfold A; exact_mod_cast qd i)
  exact ⟨V,v,fun z hz i hi => (cap z (fun j => ⟨hz.1 j,hz.2 j⟩) i hi).trans_lt (by norm_num)⟩

theorem rates_eq_family (H : Interaction) (s : ℝ) :
    rates H s = PerturbedBox.intrinsicAt r (point 53) (direction H) s := by
  funext i
  simp [rates,drift,PerturbedBox.intrinsicAt,sub_eq_add_neg]

end
end C1Hosts
