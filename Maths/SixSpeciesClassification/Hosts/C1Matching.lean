import Maths.SixSpeciesClassification.Hosts.C1Base
import Mathlib.Topology.Instances.Matrix

/-! Fill every requested edge while fixing both clone-absent nodes and every
invasion rate at those nodes. The positive interior equilibrium continues. -/
namespace C1Hosts
open Maths.Counterexample Maths.SixSpeciesClassification Filter Topology Matrix
noncomputable section

def fill (H : Interaction) (i j : Fin 6) : ℝ := if A i j = 0 then H i j else 0

private def delta (H : Interaction) (i : Fin 6) :=
  (∑ j, fill H i j * (point 54 j - point 53 j)) / (point 54 (pivot i) - point 53 (pivot i))

def direction (H : Interaction) (i j : Fin 6) :=
  fill H i j - if j = pivot i then delta H i else 0

def drift (H : Interaction) (i : Fin 6) := -(∑ j, direction H i j * point 53 j)

def matrix (H : Interaction) (s : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => A i j + s * direction H i j

def rates (H : Interaction) (s : ℝ) : State := fun i => r i + s * drift H i

private theorem same_sum (H : Interaction) (i : Fin 6) :
    ∑ j, direction H i j * point 54 j = ∑ j, direction H i j * point 53 j := by
  have diff : point 54 (pivot i) - point 53 (pivot i) ≠ 0 := by
    apply sub_ne_zero.mpr
    unfold point
    exact_mod_cast (numeric_data.2.1 i).2
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, direction, sub_mul]
  rw [Finset.sum_sub_distrib]
  simp [ite_mul,delta,diff]

theorem matched_rates (H : Interaction) (s : ℝ) (i : Fin 6) :
    perCapita (matrix H s) (rates H s) (point 54) i = perCapita A r (point 54) i ∧
    perCapita (matrix H s) (rates H s) (point 53) i = perCapita A r (point 53) i := by
  constructor <;>
    simp only [perCapita,matrix,rates,drift,add_mul,mul_assoc,Finset.sum_add_distrib,
      ← Finset.mul_sum,same_sum] <;> ring

/-- Both resident populations and all invasion rates are fixed for every parameter
value. At the first node the two missing clones contract, at the second they grow. -/
theorem matched_nodes (H : Interaction) (s : ℝ) :
    (∀ i, point 54 i * perCapita (matrix H s) (rates H s) (point 54) i = 0 ∧
          point 53 i * perCapita (matrix H s) (rates H s) (point 53) i = 0) ∧
    (perCapita (matrix H s) (rates H s) (point 54) 0 =
      perCapita (matrix H s) (rates H s) (point 54) 3) ∧
    (perCapita (matrix H s) (rates H s) (point 53) 0 =
      perCapita (matrix H s) (rates H s) (point 53) 3) ∧
    perCapita (matrix H s) (rates H s) (point 54) 0 < 0 ∧
    0 < perCapita (matrix H s) (rates H s) (point 53) 0 := by
  simp_rw [(matched_rates H s _).1, (matched_rates H s _).2, growth_point]
  constructor
  · intro i
    change (pointQ 54 i : ℝ) * _ = 0 ∧ (pointQ 53 i : ℝ) * _ = 0
    exact_mod_cast (numeric_data.2.2.2.2.1 i).2.2.2.2
  · exact_mod_cast numeric_data.2.2.2.2.2

theorem host_signs (H : Interaction)
    (keep : ∀ i j, (A i j < 0 → H i j < 0) ∧ (0 < A i j → 0 < H i j)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Maths.LotkaVolterra.SameSigns (matrix H s) H := by
  apply Filter.eventually_all.mpr
  intro i
  apply Filter.eventually_all.mpr
  intro j
  have cont : Continuous (fun s => matrix H s i j) := by unfold matrix; fun_prop
  have zero : matrix H 0 i j = A i j := by simp [matrix]
  rcases lt_trichotomy (A i j) 0 with neg | eq | pos
  · have hn := (cont.continuousAt (x:=0)).eventually (gt_mem_nhds (zero.trans_lt neg))
    filter_upwards [mem_nhdsWithin_of_mem_nhds hn] with s hs
    exact ⟨iff_of_true hs ((keep i j).1 neg), iff_of_false hs.not_gt ((keep i j).1 neg).not_gt⟩
  · have ne : j ≠ pivot i := by
      intro h
      subst j
      exact (numeric_data.2.1 i).1 (Rat.cast_eq_zero.mp eq)
    filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)) (a:=0)] with s hs
    change 0 < s at hs
    simp [matrix,direction,fill,eq,ne,mul_neg_iff,hs,hs.not_gt]
  · have hp := (cont.continuousAt (x:=0)).eventually (lt_mem_nhds (zero.symm ▸ pos))
    filter_upwards [mem_nhdsWithin_of_mem_nhds hp] with s hs
    exact ⟨iff_of_false hs.not_gt ((keep i j).2 pos).not_gt, iff_of_true hs ((keep i j).2 pos)⟩

theorem interior_equilibrium (H : Interaction) :
    ∀ᶠ s in 𝓝 (0:ℝ), ∃ z : State, (∀ i, 0 < z i) ∧
      ∀ i, perCapita (matrix H s) (rates H s) z i = 0 := by
  have m0 : matrix H 0 = A := by ext i j; simp [matrix]
  have r0 : rates H 0 = r := by funext i; simp [rates]
  have mc : Continuous (matrix H) := continuous_matrix fun i j => by unfold matrix; fun_prop
  have rc : Continuous (rates H) := continuous_pi fun i => by unfold rates; fun_prop
  have unit : IsUnit (matrix H 0).det := m0 ▸ base_regular
  have nz := mc.matrix_det.continuousAt (x:=0) |>.eventually_ne (isUnit_iff_ne_zero.mp unit)
  let z := fun s => (matrix H s)⁻¹ *ᵥ (-(rates H s))
  have invc : ContinuousAt (fun s => (matrix H s)⁻¹) 0 := by
    apply (continuousAt_matrix_inv _ _).comp mc.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp unit)
  have zc : ContinuousAt z 0 := by
    apply continuousAt_pi.mpr
    intro i
    change ContinuousAt (fun s => ∑ j, (matrix H s)⁻¹ i j * (-rates H s j)) 0
    refine tendsto_finsetSum _ fun j _ => ?_
    have entry : ContinuousAt (fun s => (matrix H s)⁻¹ i j) 0 :=
      (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp invc)
    have rate : ContinuousAt (fun s => rates H s j) 0 :=
      (continuous_apply j).continuousAt.comp rc.continuousAt
    exact entry.mul rate.neg
  have initial : A *ᵥ point 63 = -r := by
    funext i
    have h := growth_point 63 i
    rw [(numeric_data.2.2.1 i).2, Rat.cast_zero] at h
    change r i + (A *ᵥ point 63) i = 0 at h
    change _ = -(r i)
    linarith
  have z0 : z 0 = point 63 := by
    dsimp [z]
    rw [m0,r0,← initial,mulVec_mulVec,nonsing_inv_mul _ base_regular,one_mulVec]
  have pos : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i, 0 < z s i := by
    apply eventually_all.mpr
    intro i
    have hi : 0 < z 0 i := z0 ▸ Rat.cast_pos.mpr (numeric_data.2.2.1 i).1
    exact ((continuous_apply i).continuousAt.comp zc).eventually (lt_mem_nhds hi)
  filter_upwards [nz,pos] with s hs hp
  refine ⟨z s,hp,fun i => ?_⟩
  have eq : matrix H s *ᵥ z s = -(rates H s) := by
    dsimp [z]
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs),one_mulVec]
  change rates H s i + (matrix H s *ᵥ z s) i = 0
  simp [eq]

end
end C1Hosts
