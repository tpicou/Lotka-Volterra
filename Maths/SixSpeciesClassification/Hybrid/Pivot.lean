import Maths.SixSpeciesClassification.Hybrid.Edges

/-! The Cramer numerator for a missing species is its invasion rate times
a positive principal minor. Erasing a resident does not change the Cramer
numerator in its column, so the same signs also decide feasibility. -/
namespace Maths.SixSpeciesClassification.Hybrid
open Maths.Counterexample
open ProfileAFormalFaces (formalFace)
open ProfileAUVWBasis (basis basis_det_pos erase_numerator formalRate_eq_coord
  population populations_eq)
noncomputable section

variable (B : Interaction) (r : State)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))

/-- A polynomial in the entries of the interaction matrix and the growth
vector. At resident indices this is a population numerator. -/
def numerator (S : Face) (i : Species) : ℝ :=
  (basis (-B) (fun j => decide (j ∈ S))).cramer r i

private theorem erase_mask (S : Face) (i : Species) :
    (fun j => decide (j ∈ S.erase i)) =
      Function.update (fun j => decide (j ∈ S)) i false := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Finset.mem_erase, h]

include principal

theorem numerator_eq_det_mul_rate (S : Face) (i : Species) (hi : i ∉ S) :
    numerator B r S i =
      (basis (-B) (fun j => decide (j ∈ S))).det * rate B r S i := by
  rw [numerator, rate, formalRate_eq_coord B principal r S i, ite_eq_right hi]
  exact (ProfileAUVWBasis.numerator (-B) principal r _ i).symm

/-- The smaller face need not be feasible. The determinant here belongs
to the original, larger face. -/
theorem numerator_erase_eq_det_mul_resident (S : Face) (i : Species) (hi : i ∈ S) :
    numerator B r (S.erase i) i =
      (basis (-B) (fun j => decide (j ∈ S))).det * formalFace B r S i := by
  have value := congrFun (populations_eq B principal r S) i
  simp only [ProfileAUVWBasis.population, ite_eq_left hi] at value
  rw [← value, numerator, erase_mask S i]
  have exchange := erase_numerator (-B) principal r (fun j => decide (j ∈ S)) i
  exact (ProfileAUVWBasis.numerator (-B) principal r
    (Function.update (fun j => decide (j ∈ S)) i false) i).symm.trans exchange.symm

theorem feasible_iff_numerator (S : Face) :
    feasible B r S ↔ ∀ i ∈ S, 0 < numerator B r (S.erase i) i := by
  unfold feasible
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [numerator_erase_eq_det_mul_resident B r principal S i hi,
    mul_pos_iff_of_pos_left (basis_det_pos (-B) principal (fun j => decide (j ∈ S)))]

theorem rate_pos_iff_numerator (S : Face) (i : Species) (hi : i ∉ S) :
    0 < rate B r S i ↔ 0 < numerator B r S i := by
  rw [numerator_eq_det_mul_rate B r principal S i hi,
    mul_pos_iff_of_pos_left (basis_det_pos (-B) principal (fun j => decide (j ∈ S)))]

theorem rate_neg_iff_numerator (S : Face) (i : Species) (hi : i ∉ S) :
    rate B r S i < 0 ↔ numerator B r S i < 0 := by
  rw [numerator_eq_det_mul_rate B r principal S i hi]
  have pos := basis_det_pos (-B) principal (fun j => decide (j ∈ S))
  exact ⟨fun h => mul_neg_of_pos_of_neg pos h,
    fun h => lt_of_not_ge fun hn => (not_lt_of_ge (mul_nonneg pos.le hn)) h⟩

theorem rate_nonpos_iff_numerator (S : Face) (i : Species) (hi : i ∉ S) :
    rate B r S i ≤ 0 ↔ numerator B r S i ≤ 0 := by
  simpa only [not_lt] using not_congr (rate_pos_iff_numerator B r principal S i hi)

theorem rate_nonneg_iff_numerator (S : Face) (i : Species) (hi : i ∉ S) :
    0 ≤ rate B r S i ↔ 0 ≤ numerator B r S i := by
  simpa only [not_lt] using not_congr (rate_neg_iff_numerator B r principal S i hi)

theorem rate_zero_iff_numerator (S : Face) (i : Species) (hi : i ∉ S) :
    rate B r S i = 0 ↔ numerator B r S i = 0 := by
  have mn := rate_nonpos_iff_numerator B r principal S i hi
  have mx := rate_nonneg_iff_numerator B r principal S i hi
  exact ⟨fun h => le_antisymm (mn.mp h.le) (mx.mp h.ge),
    fun h => le_antisymm (mn.mpr h.le) (mx.mpr h.ge)⟩

end

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``numerator_eq_det_mul_rate, ``numerator_erase_eq_det_mul_resident,
      ``feasible_iff_numerator, ``rate_pos_iff_numerator, ``rate_neg_iff_numerator,
      ``rate_nonpos_iff_numerator, ``rate_nonneg_iff_numerator, ``rate_zero_iff_numerator] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid
